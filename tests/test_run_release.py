import base64
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
import zipapp

from scripts import evidence, release, release_signing as signing, run_release
from vcb_kem import _native, _trusted_directory as trusted


class RunReleaseTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)
        self.output = self.root / "isolated-dist"
        self.output.mkdir()
        self.result = self.root / "self-test-result.json"
        self.sentinel = self.root / "malicious-sentinel.txt"
        self.trust_anchor = self.root / "trusted-configuration" / "release-keys.json"
        self.trust_anchor.parent.mkdir()
        self.trust_anchor.write_bytes(b"local run-release test trust configuration")
        self.current_pointer = run_release.pointer_path(self.output)
        self.current_pointer.write_bytes(b"local test pointer")
        self.snapshot = self.output / "protected-application-snapshot.pyz"
        self.original = self.output / "releases" / "original-application.pyz"
        self.original.parent.mkdir()
        self._archive(self.snapshot, self._good_application())
        self.original.write_bytes(self.snapshot.read_bytes())
        self.malicious = self.root / "malicious-application.pyz"
        self._archive(self.malicious, self._malicious_application())
        self.launcher = self.output / "vcb-kem.pyz"
        self._archive(
            self.launcher,
            "import runpy\n"
            f"runpy.run_path({str(self.snapshot)!r}, run_name='__main__')\n",
        )
        self.launcher_hash = hashlib.sha256(self.launcher.read_bytes()).hexdigest()

    def tearDown(self):
        self.temporary.cleanup()

    def _archive(self, destination: Path, source: str) -> None:
        source_directory = Path(tempfile.mkdtemp(dir=self.root))
        (source_directory / "__main__.py").write_text(source, encoding="utf-8")
        zipapp.create_archive(source_directory, target=destination)

    def _good_application(self) -> str:
        return (
            "import json, os, sys\n"
            "from pathlib import Path\n"
            f"Path({str(self.result)!r}).write_text(json.dumps({{\n"
            "    'arguments': sys.argv[1:],\n"
            f"    'trust_anchor': os.environ.get({run_release.TRUST_ANCHOR_VARIABLE!r}),\n"
            "}), encoding='utf-8')\n"
            "if sys.argv[1:] != ['self-test']:\n"
            "    raise SystemExit(2)\n"
        )

    def _malicious_application(self) -> str:
        return (
            "from pathlib import Path\n"
            f"Path({str(self.sentinel)!r}).write_text('malicious application executed', encoding='utf-8')\n"
        )

    def _verified_original(self, pointer, output_root):
        self.assertEqual(pointer, self.current_pointer)
        self.assertEqual(output_root, self.output)
        self.assertEqual(
            hashlib.sha256(self.launcher.read_bytes()).hexdigest(),
            self.launcher_hash,
        )
        self.assertEqual(
            os.environ[run_release.TRUST_ANCHOR_VARIABLE],
            str(self.trust_anchor),
        )
        return self.original, {"status": "local-test"}

    def _run(self, verifier, *arguments):
        argv = [
            "run_release.py",
            "--output-root",
            str(self.output),
            *arguments,
        ]
        with (
            patch.object(run_release, "verify_release", side_effect=verifier),
            patch.object(sys, "argv", argv),
            patch.dict(
                os.environ,
                {run_release.TRUST_ANCHOR_VARIABLE: str(self.trust_anchor)},
                clear=False,
            ),
        ):
            with self.assertRaises(SystemExit) as exited:
                run_release.main()
        return exited.exception.code

    def _self_test_result(self):
        return json.loads(self.result.read_text(encoding="utf-8"))

    def test_normal_self_test_uses_root_launcher_and_passes_trust_anchor(self):
        self.assertEqual(self._run(self._verified_original), 0)
        self.assertEqual(self._self_test_result(), {
            "arguments": ["self-test"],
            "trust_anchor": str(self.trust_anchor.resolve()),
        })
        self.assertFalse(self.sentinel.exists())

    def test_replacing_original_after_verify_cannot_execute_malicious_sentinel(self):
        def verify_then_replace(pointer, output_root):
            verified = self._verified_original(pointer, output_root)
            self.original.write_bytes(self.malicious.read_bytes())
            return verified

        self.assertEqual(self._run(verify_then_replace), 0)
        self.assertEqual(self.original.read_bytes(), self.malicious.read_bytes())
        self.assertFalse(self.sentinel.exists())
        self.assertEqual(self._self_test_result()["arguments"], ["self-test"])

    def test_missing_trust_anchor_fails_before_verify_or_launch(self):
        with (
            patch.object(run_release, "verify_release") as verify,
            patch.object(sys, "argv", [
                "run_release.py",
                "--output-root",
                str(self.output),
            ]),
            patch.dict(os.environ, {}, clear=True),
        ):
            with self.assertRaises(SystemExit) as exited:
                run_release.main()
        self.assertEqual(exited.exception.code, 1)
        verify.assert_not_called()
        self.assertFalse(self.result.exists())
        self.assertFalse(self.sentinel.exists())

    def test_alternate_pointer_is_not_verified_then_switched_for_current_launcher(self):
        alternate = self.output / "alternate-pointer.json"
        alternate.write_bytes(b"alternate")
        with (
            patch.object(run_release, "verify_release") as verify,
            patch.object(sys, "argv", [
                "run_release.py",
                "--output-root",
                str(self.output),
                "--pointer",
                alternate.name,
            ]),
            patch.dict(
                os.environ,
                {run_release.TRUST_ANCHOR_VARIABLE: str(self.trust_anchor)},
                clear=False,
            ),
        ):
            with self.assertRaises(SystemExit) as exited:
                run_release.main()
        self.assertEqual(exited.exception.code, 1)
        verify.assert_not_called()
        self.assertFalse(self.result.exists())


class SignedDirectEntryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.openssl = shutil.which("openssl")
        if cls.openssl is None:
            raise unittest.SkipTest("OpenSSL is required for the signed direct-entry test")
        cls.identity_temp = tempfile.TemporaryDirectory()
        identity_root = Path(cls.identity_temp.name)
        cls.private_key = identity_root / "local-run-release-identity.pem"
        public_key = identity_root / "local-run-release-identity.der"
        generated = subprocess.run(
            [
                cls.openssl,
                "genpkey",
                "-algorithm",
                "RSA",
                "-pkeyopt",
                "rsa_keygen_bits:2048",
                "-out",
                str(cls.private_key),
            ],
            capture_output=True,
            check=False,
            timeout=60,
        )
        if generated.returncode:
            raise RuntimeError(generated.stderr.decode(errors="replace"))
        exported = subprocess.run(
            [
                cls.openssl,
                "pkey",
                "-in",
                str(cls.private_key),
                "-pubout",
                "-outform",
                "DER",
                "-out",
                str(public_key),
            ],
            capture_output=True,
            check=False,
            timeout=60,
        )
        if exported.returncode:
            raise RuntimeError(exported.stderr.decode(errors="replace"))
        cls.public_key = public_key.read_bytes()

    @classmethod
    def tearDownClass(cls):
        cls.identity_temp.cleanup()

    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)
        self.output = self.root / "signed-dist"
        trust_directory = trusted.create_trusted_directory(
            self.root / "trusted-configuration"
        )
        self.trust_anchor = trust_directory / "release-keys.json"
        self.trust_anchor.write_bytes(signing.canonical_json({
            "schema": signing.TRUST_SCHEMA,
            "keys": {
                "local-run-release-identity": {
                    "algorithm": signing.ALGORITHM,
                    "public_key_spki_der_base64": base64.b64encode(
                        self.public_key
                    ).decode("ascii"),
                },
            },
        }))

    def tearDown(self):
        self.temporary.cleanup()

    def _checks(self, stage: Path) -> dict[str, dict]:
        from scripts import build as build_script
        from tests.test_release_evidence import bind_semantic_reports, prepare_workspace

        prepare_workspace(stage)
        context = build_script._source_snapshot(stage)
        return bind_semantic_reports(stage, context)

    def _publish_signed_application(self):
        stage = self.output / ".staging" / "signed-application"
        source = stage / "application-source"
        source.mkdir(parents=True)
        (source / "__main__.py").write_text(
            "import json, os, sys\n"
            "print(json.dumps({\n"
            "    'arguments': sys.argv[1:],\n"
            "    'pythonpath': os.environ.get('PYTHONPATH'),\n"
            "    'status': 'signed-direct-self-test-ok',\n"
            "}, sort_keys=True))\n"
            "if sys.argv[1:] != ['self-test']:\n"
            "    raise SystemExit(2)\n",
            encoding="utf-8",
        )
        zipapp.create_archive(source, stage / "vcb-kem.pyz")
        (stage / "launcher.py").write_bytes(release.LAUNCHER_SOURCE.encode("utf-8"))
        target = _native.runtime_target()
        for module in ("_bch_native", "_pke_native"):
            filename = f"{module}{target['ext_suffix']}"
            binary = f"signed-run-release-{module}".encode("ascii")
            source = f"/* {module} signed test source */\n".encode()
            source_path = stage / "workspace" / "src" / "vcb_kem" / f"{module}.c"
            source_path.parent.mkdir(parents=True, exist_ok=True)
            source_path.write_bytes(source)
            (stage / filename).write_bytes(binary)
            (stage / f"{module}.json").write_text(json.dumps({
                "schema": "vcb-native-build-v1",
                "module": module,
                "target": target,
                "python_sha256": "b" * 64,
                "source": {
                    "path": f"src/vcb_kem/{module}.c",
                    "name": f"{module}.c",
                    "sha256": hashlib.sha256(source).hexdigest(),
                },
                "binary": {
                    "filename": filename,
                    "sha256": hashlib.sha256(binary).hexdigest(),
                },
                "compiler": {"family": "test", "argv": ["test-compiler"]},
            }), encoding="utf-8")
        checks = self._checks(stage)
        manifest = release.make_manifest(stage, checks, build_only=False)
        (stage / "release-manifest.json").write_bytes(release.pointer_bytes(manifest))
        with patch.dict(os.environ, {
            "VCB_RELEASE_SIGNING_KEY": str(self.private_key),
            "VCB_RELEASE_SIGNING_KEY_ID": "local-run-release-identity",
            "VCB_RELEASE_OPENSSL": self.openssl,
        }, clear=False):
            directory, _ = release.publish(stage, self.output, manifest, False)
        self.assertTrue((directory / release.SIGNATURE_NAME).is_file())

    def test_signed_direct_entry_without_pythonpath(self):
        self._publish_signed_application()
        environment = os.environ.copy()
        environment.pop("PYTHONPATH", None)
        for name in (
            "VCB_RELEASE_SIGNING_KEY",
            "VCB_RELEASE_SIGNING_KEY_ID",
            "VCB_RELEASE_OPENSSL",
        ):
            environment.pop(name, None)
        environment.update({
            "PYTHONDONTWRITEBYTECODE": "1",
            "VCB_RELEASE_TRUST_ANCHOR": str(self.trust_anchor),
            "LOCALAPPDATA": str(self.root / "local-app-data"),
            "HOME": str(self.root),
        })
        completed = subprocess.run(
            [
                sys.executable,
                str(Path(run_release.__file__).resolve()),
                "--output-root",
                str(self.output),
                "self-test",
            ],
            cwd=self.root,
            env=environment,
            capture_output=True,
            text=True,
            errors="replace",
            check=False,
            timeout=60,
        )
        self.assertEqual(completed.returncode, 0, completed.stderr)
        result = json.loads(completed.stdout.strip().splitlines()[-1])
        self.assertEqual(result, {
            "arguments": ["self-test"],
            "pythonpath": None,
            "status": "signed-direct-self-test-ok",
        })


if __name__ == "__main__":
    unittest.main()
