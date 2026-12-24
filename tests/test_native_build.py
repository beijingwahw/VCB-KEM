import contextlib
import io
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from scripts import build_native
from vcb_kem import _native, bch, pke


class NativeTargetTests(unittest.TestCase):
    def setUp(self):
        self.target = _native.runtime_target()

    def test_external_output_paths_are_printable(self):
        with tempfile.TemporaryDirectory() as directory:
            target = Path(directory).resolve() / "native.so"
            output = io.StringIO()
            with (
                patch.object(build_native, "build_natives", return_value=(target,)),
                patch.object(build_native.sys, "argv", ["build_native.py", "--output-dir", directory]),
                contextlib.redirect_stdout(output),
            ):
                build_native.main()
            self.assertEqual(output.getvalue().strip(), str(target))

    def test_debug_interpreter_selects_debug_crt_and_defines(self):
        target = self.target | {"debug": True}
        with (
            patch.object(build_native, "_vs_environment", return_value={}),
            patch.object(build_native.shutil, "which", return_value="cl"),
            patch.object(build_native, "_msvc_identity", return_value={"family": "msvc"}),
            patch.object(build_native, "_split_environment_flags", return_value={name: [] for name in ("CPPFLAGS", "CFLAGS", "LDFLAGS")}),
            patch.object(build_native, "_environment_record", return_value={}),
            patch.object(build_native, "_macro_arguments", return_value=([], "source", "python")),
            patch.object(build_native.Path, "is_file", return_value=True),
        ):
            command, _, _, _, _ = build_native._msvc_command(Path("out"), Path("work"), Path("source"), target)
        self.assertIn("/MDd", command)
        self.assertIn("/D_DEBUG", command)
        expected_library = "python314t_d.lib" if target["gil_disabled"] else "python314_d.lib"
        self.assertIn(expected_library, command)

    def test_freethreaded_target_id_does_not_collide_with_gil_target(self):
        free = self.target | {"cache_tag": "cpython-314", "gil_disabled": True}
        ordinary = free | {"gil_disabled": False}
        self.assertNotEqual(build_native.target_id(free), build_native.target_id(ordinary))
        self.assertEqual(build_native.target_id(free), f"cpython-314t-{free['platform']}")
        self.assertEqual(build_native.target_id(ordinary), f"cpython-314-{ordinary['platform']}")
        build_native.check_runtime_target(free)

    def test_freethreaded_portable_targets_define_thread_abi(self):
        with (
            tempfile.TemporaryDirectory() as directory,
            patch.object(build_native, "os") as portable_os,
        ):
            portable_os.name = "posix"
            source = Path(directory) / "source.c"
            source.write_bytes(b"int value;\n")
            for platform_name in ("linux-x86_64", "linux-aarch64", "macosx-14.0-arm64"):
                target = self.target | {"platform": platform_name, "gil_disabled": True}
                arguments, _, _ = build_native._macro_arguments(source, target)
                with self.subTest(platform=platform_name):
                    self.assertIn("-DPy_GIL_DISABLED=1", arguments)
                ordinary, _, _ = build_native._macro_arguments(
                    source, target | {"gil_disabled": False}
                )
                self.assertNotIn("-DPy_GIL_DISABLED=1", ordinary)

    def test_freethreaded_msvc_uses_thread_abi(self):
        if os.name != "nt":
            self.skipTest("MSVC free-threaded ABI is Windows-specific")
        target = self.target | {"gil_disabled": True, "debug": False}
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "source.c"
            source.write_bytes(b"int value;\n")
            arguments, _, _ = build_native._macro_arguments(source, target)
            self.assertIn("/DPy_GIL_DISABLED=1", arguments)
        with (
            patch.object(build_native, "_vs_environment", return_value={}),
            patch.object(build_native.shutil, "which", return_value="cl"),
            patch.object(build_native, "_msvc_identity", return_value={"family": "msvc"}),
            patch.object(build_native, "_split_environment_flags", return_value={name: [] for name in ("CPPFLAGS", "CFLAGS", "LDFLAGS")}),
            patch.object(build_native, "_environment_record", return_value={}),
            patch.object(build_native, "_macro_arguments", return_value=([], "source", "python")),
            patch.object(build_native.Path, "is_file", return_value=True),
        ):
            command, _, _, _, _ = build_native._msvc_command(Path("out"), Path("work"), Path("source"), target)
        self.assertIn("python314t.lib", command)
        self.assertNotIn("python314_d.lib", command)

    def test_cc_wrappers_are_an_explicit_unsupported_configuration(self):
        with (
            patch.dict(os.environ, {"CC": "ccache gcc"}),
            patch.object(build_native, "_portable_identity") as identity,
        ):
            with self.assertRaisesRegex(RuntimeError, "one compiler executable"):
                build_native._portable_command(Path("out"), Path("source"), self.target, None)
        identity.assert_not_called()

    def test_implicit_compiler_options_are_an_explicit_unsupported_configuration(self):
        for name, value in (
            ("CL", "/O0"),
            ("_CL_", "/O0"),
            ("LINK", "/DEBUG"),
            ("_LINK_", "/DEBUG"),
            ("CCC_OVERRIDE_OPTIONS", "+-O0"),
            ("GCC_SPECS", "injected.spec"),
        ):
            with self.subTest(name=name):
                with self.assertRaisesRegex(RuntimeError, name):
                    build_native._environment_record({name: value})
        with (
            patch.dict(os.environ, {"CCC_OVERRIDE_OPTIONS": "+-O0"}),
            patch.object(build_native.shutil, "which", return_value="clang"),
            patch.object(build_native, "_portable_identity") as identity,
        ):
            with self.assertRaisesRegex(RuntimeError, "CCC_OVERRIDE_OPTIONS"):
                build_native._portable_command(Path("out"), Path("source"), self.target, "clang")
        identity.assert_not_called()

    def test_clang_default_config_is_disabled(self):
        for family in ("gcc", "clang"):
            with self.subTest(family=family):
                with (
                    patch.dict(os.environ, {}, clear=True),
                    patch.object(build_native.shutil, "which", side_effect=lambda name, path: name),
                    patch.object(build_native, "_portable_identity", return_value={"family": family}),
                    patch.object(build_native, "_macro_arguments", return_value=([], "source", "python")),
                ):
                    command, _, _, _, _ = build_native._portable_command(
                        Path("out"), Path("source"), self.target, family
                    )
                self.assertEqual("--no-default-config" in command, family == "clang")
                self.assertIn("-O2", command)

    def test_current_interpreter_has_an_explicit_target(self):
        build_native.check_runtime_target(self.target)
        self.assertEqual(self.target["python_version"][:2], [3, 14])
        self.assertTrue(self.target["ext_suffix"])

    def test_unsupported_abi_and_platform_fail_closed(self):
        for key, value in (
            ("implementation", "pypy"),
            ("python_version", [3, 13, 9]),
            ("platform", "linux-riscv64"),
            ("pointer_bits", 16),
        ):
            target = self.target | {key: value}
            with self.subTest(key=key, value=value):
                with self.assertRaisesRegex(RuntimeError, "unsupported|not supported|required"):
                    build_native.check_runtime_target(target)

    def test_msvc_environment_is_selected_by_interpreter_architecture(self):
        if os.name != "nt":
            self.skipTest("MSVC environment is Windows-specific")
        for platform_name, script, architecture in (
            ("win-amd64", "vcvars64.bat", "x64"),
            ("win32", "vcvars32.bat", "x86"),
            ("win-arm64", "vcvarsarm64.bat", "arm64"),
        ):
            target = self.target | {"platform": platform_name}
            outputs = ["C:\\VS", f"VSCMD_ARG_TGT_ARCH={architecture}\nPATH=C:\\MSVC\n"]
            with (
                patch.object(build_native.shutil, "which", side_effect=[None, "cl"]),
                patch.object(build_native.Path, "is_file", return_value=True),
                patch.object(build_native.subprocess, "check_output", side_effect=outputs) as run,
                patch.dict(os.environ, {"VSCMD_ARG_TGT_ARCH": ""}),
            ):
                build_native._vs_environment(target)
            self.assertIn(script, run.call_args_list[1].args[0])

    def test_preconfigured_wrong_msvc_target_fails(self):
        if os.name != "nt":
            self.skipTest("MSVC environment is Windows-specific")
        with (
            patch.dict(os.environ, {"VSCMD_ARG_TGT_ARCH": "x64"}),
            self.assertRaisesRegex(RuntimeError, "does not match"),
        ):
            build_native._vs_environment(self.target | {"platform": "win-arm64"})

    def test_portable_compiler_identity_and_target_are_checked(self):
        target = self.target | {"platform": "linux-x86_64", "machine": "x86_64"}

        def identity(command, environment, **kwargs):
            if "--version" in command:
                return {"returncode": 0, "stdout": "clang version 20", "stderr": ""}
            if "-dM" in command:
                return {"returncode": 0, "stdout": "#define __clang__ 1\n#define __clang_major__ 20\n", "stderr": ""}
            return {"returncode": 0, "stdout": "x86_64-pc-linux-gnu\n", "stderr": ""}

        with patch.object(build_native, "_run_identity", side_effect=identity):
            result = build_native._portable_identity(["clang"], {}, target, "clang")
            self.assertEqual(result["family"], "clang")
            with self.assertRaisesRegex(RuntimeError, "requested gcc"):
                build_native._portable_identity(["clang"], {}, target, "gcc")
        with patch.object(build_native, "_run_identity", side_effect=lambda *args, **kwargs: {
            "returncode": 0,
            "stdout": "aarch64-linux-gnu" if "-dumpmachine" in args[0] else "#define __GNUC__ 13",
            "stderr": "",
        }):
            with self.assertRaisesRegex(RuntimeError, "does not match"):
                build_native._portable_identity(["gcc"], {}, target, "gcc")

    def test_clang_default_config_capability_is_probed(self):
        target = self.target | {"platform": "linux-x86_64", "machine": "x86_64"}

        def identity(command, environment, **kwargs):
            if "--no-default-config" in command:
                return {"returncode": 1, "stdout": "", "stderr": "unsupported option"}
            if "--version" in command:
                return {"returncode": 0, "stdout": "clang version 20", "stderr": ""}
            if "-dM" in command:
                return {"returncode": 0, "stdout": "#define __clang__ 1\n", "stderr": ""}
            return {"returncode": 0, "stdout": "x86_64-pc-linux-gnu\n", "stderr": ""}

        with patch.object(build_native, "_run_identity", side_effect=identity):
            with self.assertRaisesRegex(RuntimeError, "no-default-config.*unsupported option"):
                build_native._portable_identity(["clang"], {}, target, "clang")

        def supported(command, environment, **kwargs):
            if "--no-default-config" in command:
                return {
                    "returncode": 0,
                    "stdout": "clang version 20",
                    "stderr": "",
                    "argv": command,
                }
            return identity(command, environment, **kwargs)

        with patch.object(build_native, "_run_identity", side_effect=supported):
            result = build_native._portable_identity(["clang"], {}, target, "clang")
        self.assertEqual(result["config_probe"]["argv"], ["clang", "--no-default-config", "--version"])

    def test_binary_header_validation(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "native.bin"
            if self.target["platform"] in build_native.PE_MACHINES:
                content = bytearray(512)
                content[:2] = b"MZ"
                struct.pack_into("<I", content, 0x3C, 0x80)
                content[0x80:0x84] = b"PE\0\0"
                struct.pack_into("<H", content, 0x84, build_native.PE_MACHINES[self.target["platform"]])
                struct.pack_into("<H", content, 0x98, 0x20B if self.target["pointer_bits"] == 64 else 0x10B)
                path.write_bytes(content)
                self.assertEqual(build_native.validate_binary(path, self.target)["format"], "PE")
                struct.pack_into("<H", content, 0x84, 0)
                path.write_bytes(content)
            elif self.target["platform"].startswith("macosx-"):
                arm = self.target["machine"] == "arm64"
                content = MacOSNativeTargetTests._macho(
                    0x0100000C if arm else 0x01000007, 0 if arm else 3)
                path.write_bytes(content)
                self.assertEqual(build_native.validate_binary(path, self.target)["format"], "Mach-O")
                content[4:8] = bytes(4)
                path.write_bytes(content)
            else:
                content = bytearray(64)
                content[:7] = b"\x7fELF" + bytes((2, 1, 1))
                content[16:18] = (3).to_bytes(2, "little")
                content[18:20] = build_native.ELF_MACHINES[self.target["platform"]].to_bytes(2, "little")
                path.write_bytes(content)
                self.assertEqual(build_native.validate_binary(path, self.target)["format"], "ELF")
                content[18:20] = (0).to_bytes(2, "little")
                path.write_bytes(content)
            message = "Mach-O CPU type" if self.target["platform"].startswith("macosx-") else "architecture"
            with self.assertRaisesRegex(RuntimeError, message):
                build_native.validate_binary(path, self.target)


class MacOSNativeTargetTests(unittest.TestCase):
    def setUp(self):
        self.target = _native.runtime_target()

    def _target(self, platform):
        return self.target | {
            "platform": platform,
            "machine": platform.rsplit("-", 1)[-1],
            "soabi": "cpython-314-darwin",
            "ext_suffix": ".cpython-314-darwin.so",
        }

    @staticmethod
    def _macho(cpu_type, cpu_subtype, file_type=8):
        content = bytearray(64)
        content[:4] = b"\xcf\xfa\xed\xfe"
        content[4:8] = cpu_type.to_bytes(4, "little")
        content[8:12] = cpu_subtype.to_bytes(4, "little")
        content[12:16] = file_type.to_bytes(4, "little")
        return content

    def test_macos_targets_are_strictly_scoped(self):
        for platform in ("macosx-14.0-arm64", "macosx-15.0-x86_64"):
            with self.subTest(platform=platform):
                build_native.check_runtime_target(self._target(platform))
        for platform in ("macosx-latest-arm64", "darwin-arm64", "macosx-14.0-i386", "macosx-14.0-arm64e"):
            with self.subTest(platform=platform):
                with self.assertRaisesRegex(RuntimeError, "unsupported native target platform"):
                    build_native.check_runtime_target(self._target(platform))

    def test_apple_clang_uses_bundle_and_dynamic_lookup(self):
        target = self._target("macosx-14.0-arm64")
        with (
            patch.dict(os.environ, {}, clear=True),
            patch.object(build_native.shutil, "which", return_value="cc"),
            patch.object(build_native, "_portable_identity", return_value={"family": "clang"}),
            patch.object(build_native, "_macro_arguments", return_value=([], "source", "python")),
        ):
            command, _, _, _, _ = build_native._portable_command(
                Path("out"), Path("source"), target, "clang"
            )
        self.assertEqual(command[command.index("-bundle"):command.index("-bundle") + 3], ["-bundle", "-undefined", "dynamic_lookup"])
        self.assertNotIn("-shared", command)

    def test_macho_headers_match_cpu_subtype_and_bundle(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "native.so"
            for platform, cpu_type, cpu_subtype in (
                ("macosx-14.0-arm64", 0x0100000C, 0),
                ("macosx-15.0-x86_64", 0x01000007, 3),
            ):
                with self.subTest(platform=platform):
                    path.write_bytes(self._macho(cpu_type, cpu_subtype))
                    header = build_native.validate_binary(path, self._target(platform))
                    self.assertEqual(header["format"], "Mach-O")
                    self.assertEqual(header["magic"], 0xFEEDFACF)
                    self.assertEqual(header["cpu_type"], cpu_type)
                    self.assertEqual(header["cpu_subtype"], cpu_subtype)
                    self.assertEqual(header["file_type"], 8)

    def test_macho_cpu_subtype_ignores_capability_bits(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "native.so"
            for platform, cpu_type, cpu_subtype in (
                ("macosx-14.0-arm64", 0x0100000C, 0),
                ("macosx-15.0-x86_64", 0x01000007, 3),
            ):
                with self.subTest(platform=platform):
                    subtype_with_capabilities = cpu_subtype | 0xA5000000
                    path.write_bytes(self._macho(cpu_type, subtype_with_capabilities))
                    header = build_native.validate_binary(path, self._target(platform))
                    self.assertEqual(header["cpu_subtype"], subtype_with_capabilities)

    def test_macho_rejects_arm64e_and_wrong_cpu_subtypes(self):
        cases = (
            ("arm64e", "macosx-14.0-arm64", 0x0100000C, 2),
            ("arm64e-capabilities", "macosx-14.0-arm64", 0x0100000C, 0xA5000002),
            ("arm64-subtype", "macosx-14.0-arm64", 0x0100000C, 3),
            ("x86_64-subtype", "macosx-15.0-x86_64", 0x01000007, 0),
        )
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "native.so"
            for case, platform, cpu_type, cpu_subtype in cases:
                with self.subTest(case=case):
                    path.write_bytes(self._macho(cpu_type, cpu_subtype))
                    with self.assertRaisesRegex(RuntimeError, "CPU subtype"):
                        build_native.validate_binary(path, self._target(platform))

    def test_macho_rejects_fat_wrong_cpu_class_and_type(self):
        target = self._target("macosx-14.0-arm64")
        cases = {
            "fat": (b"\xca\xfe\xba\xbe", "universal/fat"),
            "cpu": (0x01000007, "CPU type"),
            "class": (b"\xce\xfa\xed\xfe", "class/endianness"),
            "type": (0x6, "MH_BUNDLE"),
        }
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "native.so"
            for case, (value, message) in cases.items():
                with self.subTest(case=case):
                    content = self._macho(0x0100000C, 0)
                    if case == "fat":
                        content[:4] = value
                    elif case == "cpu":
                        content[4:8] = value.to_bytes(4, "little")
                    elif case == "class":
                        content[:4] = value
                    else:
                        content[12:16] = value.to_bytes(4, "little")
                    path.write_bytes(content)
                    with self.assertRaisesRegex(RuntimeError, message):
                        build_native.validate_binary(path, target)


class NativeContractTests(unittest.TestCase):
    def _write_contract(self, root: Path) -> dict:
        target = _native.runtime_target()
        source = b"static int value;\n"
        binary = b"native binary fixture"
        (root / "_bch_native.c").write_bytes(source)
        filename = f"_bch_native{target['ext_suffix']}"
        (root / filename).write_bytes(binary)
        document = {
            "schema": "vcb-native-build-v1",
            "module": "_bch_native",
            "target": target,
            "python_sha256": "python-source-id",
            "source": {"name": "_bch_native.c", "sha256": _native.sha256(source)},
            "binary": {"filename": filename, "sha256": _native.sha256(binary)},
        }
        (root / "_bch_native.json").write_text(json.dumps(document), encoding="utf-8")
        return document

    def test_source_and_binary_tampering_are_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self._write_contract(root)
            with (
                patch.object(_native.importlib.resources, "files", return_value=root),
                patch.object(_native, "_binary_directory", return_value=root),
                patch.object(_native, "python_source_id", return_value="python-source-id"),
            ):
                _native._verify_manifest("_bch_native")
                (root / "_bch_native.c").write_bytes(b"changed")
                with self.assertRaisesRegex(RuntimeError, "C source"):
                    _native._verify_manifest("_bch_native")
                self._write_contract(root)
                filename = f"_bch_native{_native.runtime_target()['ext_suffix']}"
                (root / filename).write_bytes(b"changed")
                with self.assertRaisesRegex(RuntimeError, "binary hash"):
                    _native._verify_manifest("_bch_native")
                self._write_contract(root)
                with patch.object(_native, "python_source_id", return_value="different"):
                    with self.assertRaisesRegex(RuntimeError, "Python source"):
                        _native._verify_manifest("_bch_native")

    def test_actual_loaded_modules_match_source_and_compiler_records(self):
        self.assertEqual(_native.python_source_id(), _native.python_source_id())
        for wrapper in (bch, pke):
            with self.subTest(module=wrapper.__name__):
                module = wrapper._native_module()
                metadata = _native.native_metadata(module)
                loaded = Path(module.__file__).resolve()
                self.assertEqual(Path(metadata["loaded_binary"]["path"]), loaded)
                self.assertEqual(metadata["loaded_binary"]["sha256"], _native.sha256(loaded.read_bytes()))
                source = loaded.parent / metadata["source"]["name"]
                if not source.is_file():
                    source = Path(__file__).resolve().parent.parent / metadata["source"]["path"]
                self.assertEqual(metadata["source"]["sha256"], _native.sha256(source.read_bytes()))
                self.assertEqual(metadata["python_sha256"], _native.python_source_id())
                self.assertTrue(metadata["compiler"]["argv"])
                self.assertTrue(metadata["compiler"]["version"])
                self.assertIn("environment", metadata["compiler"])


class NativeImportIsolationTests(unittest.TestCase):
    def _run_json(self, source_root, code):
        environment = os.environ.copy()
        environment["PYTHONPATH"] = os.pathsep.join((str(source_root), str(build_native.ROOT)))
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        completed = subprocess.run(
            [sys.executable, "-c", code],
            cwd=build_native.ROOT,
            env=environment,
            capture_output=True,
            text=True,
            timeout=30,
        )
        self.assertEqual(completed.returncode, 0, completed.stderr)
        return json.loads(completed.stdout)

    def test_direct_import_preserves_paths_and_source_binding(self):
        code = (
            "import json,sys\n"
            "before = list(sys.path)\n"
            "from scripts import build_native\n"
            "assert sys.path == before\n"
            "assert not any(name == 'vcb_kem' or name.startswith('vcb_kem.') for name in sys.modules)\n"
            "print(json.dumps({"
            "'target': build_native.runtime_target(),"
            "'python_sha256': build_native.python_source_id(),"
            "'python_sources': build_native.python_source_hashes()"
            "}))\n"
        )
        result = self._run_json(build_native.ROOT, code)
        self.assertEqual(result["target"], _native.runtime_target())
        self.assertEqual(result["python_sha256"], _native.python_source_id())
        self.assertEqual(result["python_sources"], _native.python_source_hashes())

    def test_arm64_audit_import_does_not_replace_candidate_source(self):
        with tempfile.TemporaryDirectory(dir=os.environ.get("VCB_TEST_TEMP")) as directory:
            stage = Path(directory) / "source"
            shutil.copytree(
                build_native.ROOT / "src",
                stage,
                ignore=shutil.ignore_patterns(
                    "__pycache__", "*.pyc", "*.pyd", "*.so", "*.pdb", "*.lib", "*.exp",
                    "_bch_native.json", "_pke_native.json",
                ),
            )
            target = {"platform": "candidate-import-fixture"}
            (stage / "vcb_kem" / "_bch_native.json").write_text(
                json.dumps({"schema": "vcb-native-build-v1", "module": "_bch_native", "target": target}),
                encoding="utf-8",
            )
            code = (
                "import json,sys\n"
                "from scripts import arm64_native_audit\n"
                "import vcb_kem\n"
                "from vcb_kem import bch,_native\n"
                "document,_ = _native._read_manifest('_bch_native')\n"
                "print(json.dumps({"
                "'package': vcb_kem.__file__,"
                "'bch': bch.__file__,"
                "'target': document['target'],"
                "'sys_path': sys.path"
                "}))\n"
            )
            result = self._run_json(stage, code)
            self.assertEqual(Path(result["package"]).resolve(), (stage / "vcb_kem" / "__init__.py").resolve())
            self.assertEqual(Path(result["bch"]).resolve(), (stage / "vcb_kem" / "bch.py").resolve())
            self.assertEqual(result["target"], target)
            self.assertNotIn(str(build_native.ROOT / "src"), result["sys_path"])


if __name__ == "__main__":
    unittest.main()
