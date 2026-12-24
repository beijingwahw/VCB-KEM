import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

from vcb_kem import _native, _trusted_directory


class NativeLoadingTests(unittest.TestCase):
    module = "_bch_native"
    fullname = f"vcb_kem.{module}"

    def setUp(self):
        self.previous = sys.modules.pop(self.fullname, None)
        self.addCleanup(self._restore_module)

    def _restore_module(self):
        sys.modules.pop(self.fullname, None)
        if self.previous is not None:
            sys.modules[self.fullname] = self.previous

    def _document(self, content: bytes) -> dict:
        return {
            "python_sha256": "11" * 32,
            "source": {"sha256": "22" * 32},
            "target": {
                "soabi": "test-abi",
                "pointer_bits": 64,
                "byteorder": sys.byteorder,
            },
            "binary": {
                "filename": f"{self.module}{_native.runtime_target()['ext_suffix']}",
                "sha256": _native.sha256(content),
            },
        }

    def _fake_loader(self, document, on_load, info=None):
        expected = info if info is not None else {
            "source_sha256": document["source"]["sha256"],
            "python_sha256": document["python_sha256"],
            "abi": document["target"]["soabi"],
            "pointer_bits": document["target"]["pointer_bits"],
            "byteorder": document["target"]["byteorder"],
        }

        def make_spec(fullname, path):
            loaded = SimpleNamespace(
                __name__=fullname,
                __file__=str(path),
                _vcb_build_info=lambda: expected,
            )

            def exec_module(module):
                on_load(Path(path))
                return None

            return SimpleNamespace(
                loader=SimpleNamespace(exec_module=exec_module),
                loaded=loaded,
            )

        return make_spec, lambda spec: spec.loaded

    def test_replacement_after_manifest_verification_is_rejected_before_copy(self):
        content = b"verified native bytes"
        document = self._document(content)
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / document["binary"]["filename"]
            source.write_bytes(content)

            def verify(_module):
                self.assertEqual(source.read_bytes(), content)
                source.write_bytes(b"attacker replacement")
                return document, b"manifest", source

            with (
                patch.object(
                    _native,
                    "_trusted_native_root",
                    side_effect=lambda: _native._ensure_private_directory(root / "trusted"),
                ),
                patch.object(_native, "_verify_manifest", side_effect=verify),
                patch.object(_native, "spec_from_file_location") as make_spec,
            ):
                with self.assertRaisesRegex(RuntimeError, "before protected copy"):
                    _native.load_native(self.module)
                make_spec.assert_not_called()

    def test_loader_receives_protected_copy_when_original_is_replaced(self):
        content = b"verified native bytes"
        document = self._document(content)
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            trusted = root / "trusted"
            source = root / document["binary"]["filename"]
            source.write_bytes(content)
            with patch.object(
                _native,
                "_trusted_native_root",
                side_effect=lambda: _native._ensure_private_directory(trusted),
            ):
                protected = _native._protected_binary_path(self.module, document)
                stale = protected.parent / f".{self.module}-crashed.tmp"
                stale.write_bytes(b"incomplete crash residue")
                os.utime(stale, (0, 0))

                def replace_original(loaded_path):
                    self.assertEqual(loaded_path, protected)
                    self.assertEqual(loaded_path.read_bytes(), content)
                    source.write_bytes(b"attacker replacement")

                make_spec, from_spec = self._fake_loader(document, replace_original)
                with (
                    patch.object(_native, "_verify_manifest", return_value=(document, b"manifest", source)),
                    patch.object(_native, "spec_from_file_location", side_effect=make_spec) as spec_factory,
                    patch.object(_native, "module_from_spec", side_effect=from_spec),
                ):
                    loaded = _native.load_native(self.module)
                    self.assertIs(_native.load_native(self.module), loaded)

                self.assertEqual(Path(loaded.__file__), protected)
                self.assertEqual(protected.read_bytes(), content)
                self.assertEqual(source.read_bytes(), b"attacker replacement")
                self.assertEqual(protected.name, document["binary"]["filename"])
                self.assertIn(document["binary"]["sha256"], protected.parent.name)
                self.assertIn(document["python_sha256"][:16], protected.parent.name)
                self.assertFalse(stale.exists())
                self.assertEqual(list(protected.parent.glob("*.tmp")), [])
                spec_factory.assert_called_once()

    def test_modified_cached_file_is_not_loaded_or_overwritten(self):
        content = b"verified native bytes"
        document = self._document(content)
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / document["binary"]["filename"]
            source.write_bytes(content)
            with (
                patch.object(
                    _native,
                    "_trusted_native_root",
                    side_effect=lambda: _native._ensure_private_directory(root / "trusted"),
                ),
                patch.object(_native, "_verify_manifest", return_value=(document, b"manifest", source)),
                patch.object(_native, "spec_from_file_location") as make_spec,
            ):
                protected = _native._protected_binary_path(self.module, document)
                protected.write_bytes(b"cache replacement")
                with self.assertRaisesRegex(RuntimeError, "trusted native binary hash mismatch"):
                    _native.load_native(self.module)
                make_spec.assert_not_called()
                self.assertEqual(protected.read_bytes(), b"cache replacement")
                self.assertNotIn(self.fullname, sys.modules)

    def test_every_failed_new_load_cleans_sys_modules_without_fallback(self):
        content = b"verified native bytes"
        document = self._document(content)
        cases = (
            ("initialization", "initialization failed"),
            ("identity", "embedded native build identity mismatch"),
            ("protected-hash", "trusted native binary hash mismatch"),
        )
        for case, message in cases:
            with self.subTest(case=case), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                source = root / document["binary"]["filename"]
                source.write_bytes(content)

                def on_load(path):
                    self.assertNotEqual(path, source)
                    if case == "initialization":
                        raise RuntimeError("initialization failed")
                    if case == "protected-hash":
                        path.write_bytes(b"post-load cache replacement")

                info = {"invalid": True} if case == "identity" else None
                make_spec, from_spec = self._fake_loader(document, on_load, info=info)
                with (
                    patch.object(
                        _native,
                        "_trusted_native_root",
                        side_effect=lambda: _native._ensure_private_directory(root / "trusted"),
                    ),
                    patch.object(
                        _native,
                        "_verify_manifest",
                        return_value=(document, b"manifest", source),
                    ),
                    patch.object(_native, "spec_from_file_location", side_effect=make_spec) as spec_factory,
                    patch.object(_native, "module_from_spec", side_effect=from_spec),
                ):
                    with self.assertRaisesRegex(RuntimeError, message):
                        _native.load_native(self.module)
                    self.assertNotIn(self.fullname, sys.modules)
                    spec_factory.assert_called_once()

    def test_preexisting_original_path_module_is_not_accepted(self):
        content = b"verified native bytes"
        document = self._document(content)
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / document["binary"]["filename"]
            source.write_bytes(content)
            sys.modules[self.fullname] = SimpleNamespace(__file__=str(source))
            with (
                patch.object(
                    _native,
                    "_trusted_native_root",
                    side_effect=lambda: _native._ensure_private_directory(root / "trusted"),
                ),
                patch.object(_native, "_verify_manifest", return_value=(document, b"manifest", source)),
                patch.object(_native, "spec_from_file_location") as make_spec,
            ):
                with self.assertRaisesRegex(RuntimeError, "already loaded from another path"):
                    _native.load_native(self.module)
                make_spec.assert_not_called()

    def test_unsupported_trusted_directory_fails_without_insecure_fallback(self):
        api = SimpleNamespace(
            TrustedDirectoryError=_trusted_directory.TrustedDirectoryError,
            verify_trusted_directory=Mock(
                side_effect=_trusted_directory.UnsupportedPlatformError("unsupported test platform")
            ),
            create_trusted_directory=Mock(),
        )
        with tempfile.TemporaryDirectory() as directory:
            with patch.object(_native.importlib, "import_module", return_value=api):
                with self.assertRaisesRegex(_trusted_directory.UnsupportedPlatformError, "unsupported"):
                    _native._ensure_private_directory(Path(directory))
            api.create_trusted_directory.assert_not_called()

    def test_real_cold_load_uses_protected_path_and_preserves_source_binding(self):
        source_root = Path(_native.__file__).resolve().parents[1]
        code = r"""
import json
from pathlib import Path
import sys
from vcb_kem import _native, bch, pke
manifest, _ = _native._read_manifest("_bch_native")
original = _native._binary_directory() / manifest["binary"]["filename"]
original_content = original.read_bytes()
real_spec_from_file_location = _native.spec_from_file_location

def replace_original_after_copy(fullname, path):
    assert fullname == "vcb_kem._bch_native"
    assert Path(path).resolve() != original.resolve()
    original.write_bytes(b"original replaced after protected copy")
    return real_spec_from_file_location(fullname, path)

_native.spec_from_file_location = replace_original_after_copy
try:
    message = bytes(range(16))
    encoded = bch.encode_block(message)
    assert bch.decode_block(encoded) == (message, True)
    assert original.read_bytes() == b"original replaced after protected copy"
finally:
    _native.spec_from_file_location = real_spec_from_file_location
    original.write_bytes(original_content)

assert len(pke.derive_key(bytes(32), bytes(1576))) == 32
result = []
for module in (bch._native_module(), pke._native_module()):
    document = _native.native_metadata(module)
    path = Path(module.__file__).resolve()
    loaded = document["loaded_binary"]
    assert path == Path(loaded["path"])
    assert path.name == document["binary"]["filename"]
    expected_directory = (
        f"{module.__name__.rsplit('.', 1)[-1]}-"
        f"{document['python_sha256'][:16]}-{document['binary']['sha256']}"
    )
    assert path.parent.name == expected_directory
    assert document["python_sha256"] == _native.python_source_id()
    assert loaded["python_sha256"] == document["python_sha256"]
    assert loaded["sha256"] == document["binary"]["sha256"]
    assert loaded["sha256"] == _native.sha256(path.read_bytes())
    assert loaded["source"] == "verified-per-user-copy"
    assert "verified open handles" in loaded["trust_boundary"]
    assert "same-user" in loaded["trust_boundary"]
    assert "dependent-DLL" in loaded["trust_boundary"]
    assert "fail closed" in loaded["trust_boundary"]
    assert sys.modules[module.__name__] is module
    result.append(str(path))
print(json.dumps(result))
"""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "home").mkdir()
            environment = os.environ.copy()
            environment["PYTHONPATH"] = str(source_root)
            environment["PYTHONDONTWRITEBYTECODE"] = "1"
            environment["LOCALAPPDATA"] = str(root / "local")
            environment["HOME"] = str(root / "home")
            completed = subprocess.run(
                [sys.executable, "-c", code],
                cwd=root,
                env=environment,
                capture_output=True,
                text=True,
                timeout=30,
            )
            self.assertEqual(completed.returncode, 0, completed.stderr)
            loaded = [Path(item) for item in json.loads(completed.stdout)]
            self.assertEqual(len(loaded), 2)
            for path in loaded:
                self.assertTrue(path.is_relative_to(root), path)
                self.assertNotEqual(path.parent, source_root / "vcb_kem")
            self.assertEqual(list(root.rglob("*.tmp")), [])


if __name__ == "__main__":
    unittest.main()
