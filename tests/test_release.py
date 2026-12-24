import base64
import io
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
import zipfile

from scripts import evidence, release, release_signing as signing
from vcb_kem import _native, _trusted_directory as trusted, bch, pke


class ReleaseTransactionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.openssl = shutil.which("openssl")
        if cls.openssl is None:
            raise unittest.SkipTest("OpenSSL is required for real release signing tests")
        cls.identity_temp = tempfile.TemporaryDirectory()
        identity_root = Path(cls.identity_temp.name)
        cls.private_keys = {}
        cls.public_keys = {}
        for name in ("local-test-identity", "other-local-test-identity"):
            private_key = identity_root / f"{name}.pem"
            public_key = identity_root / f"{name}.der"
            generated = subprocess.run(
                [cls.openssl, "genpkey", "-algorithm", "RSA", "-pkeyopt",
                 "rsa_keygen_bits:2048", "-out", str(private_key)],
                capture_output=True, check=False, timeout=60,
            )
            if generated.returncode:
                raise RuntimeError(generated.stderr.decode(errors="replace"))
            exported = subprocess.run(
                [cls.openssl, "pkey", "-in", str(private_key), "-pubout",
                 "-outform", "DER", "-out", str(public_key)],
                capture_output=True, check=False, timeout=60,
            )
            if exported.returncode:
                raise RuntimeError(exported.stderr.decode(errors="replace"))
            cls.private_keys[name] = private_key
            cls.public_keys[name] = public_key.read_bytes()

    @classmethod
    def tearDownClass(cls):
        cls.identity_temp.cleanup()

    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)
        self.output = self.root / "output"
        trust_directory = trusted.create_trusted_directory(self.root / "trusted-configuration")
        self.trust = trust_directory / "release-keys.json"
        self.trust.write_bytes(signing.canonical_json({
            "schema": signing.TRUST_SCHEMA,
            "keys": {
                "local-test-identity": {
                    "algorithm": signing.ALGORITHM,
                    "public_key_spki_der_base64": base64.b64encode(
                        self.public_keys["local-test-identity"]
                    ).decode("ascii"),
                },
            },
        }))
        self.environment = patch.dict(os.environ, {
            "VCB_RELEASE_SIGNING_KEY": str(self.private_keys["local-test-identity"]),
            "VCB_RELEASE_SIGNING_KEY_ID": "local-test-identity",
            "VCB_RELEASE_OPENSSL": self.openssl,
            "VCB_RELEASE_TRUST_ANCHOR": str(self.trust),
            "LOCALAPPDATA": str(self.root / "local-app-data"),
            "HOME": str(self.root),
        })
        self.environment.start()

    def tearDown(self):
        self.environment.stop()
        self.temporary.cleanup()

    def _checks(self, stage: Path, build_only: bool = False) -> dict[str, dict]:
        from scripts import build as build_script
        from tests.test_release_evidence import bind_semantic_reports, prepare_workspace

        shutil.rmtree(stage / "evidence", ignore_errors=True)
        prepare_workspace(stage)
        context = build_script._source_snapshot(stage)
        return bind_semantic_reports(stage, context, build_only)

    def _stage(self, content: bytes) -> tuple[Path, dict]:
        stage = self.output / ".staging" / f"stage-{len(list(self.output.glob('.staging/stage-*')))}"
        stage.mkdir(parents=True)
        (stage / "vcb-kem.pyz").write_bytes(content)
        (stage / "launcher.py").write_bytes(release.LAUNCHER_SOURCE.encode("utf-8"))
        target = _native.runtime_target()
        for module in ("_bch_native", "_pke_native"):
            filename = f"{module}{target['ext_suffix']}"
            binary = f"binary-{module}".encode()
            source = f"/* {module} test source */\n".encode()
            source_path = stage / "workspace" / "src" / "vcb_kem" / f"{module}.c"
            source_path.parent.mkdir(parents=True, exist_ok=True)
            source_path.write_bytes(source)
            (stage / filename).write_bytes(binary)
            (stage / f"{module}.json").write_text(json.dumps({
                "schema": "vcb-native-build-v1",
                "module": module,
                "target": target,
                "python_sha256": "a" * 64,
                "source": {
                    "path": f"src/vcb_kem/{module}.c",
                    "name": f"{module}.c",
                    "sha256": _native.sha256(source),
                },
                "binary": {"filename": filename, "sha256": _native.sha256(binary)},
                "compiler": {"family": "test", "argv": ["test-compiler"]},
            }), encoding="utf-8")
        checks = self._checks(stage)
        manifest = release.make_manifest(stage, checks, build_only=False)
        (stage / "release-manifest.json").write_text(
            json.dumps(manifest, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
        )
        return stage, manifest

    def _publish_application(self, main: str, extra: dict[str, str] | None = None):
        stage, _ = self._stage(b"placeholder")
        source = stage / "application-source"
        source.mkdir()
        (source / "__main__.py").write_text(main, encoding="utf-8")
        for name, content in (extra or {}).items():
            (source / name).write_text(content, encoding="utf-8")
        zipapp.create_archive(source, stage / "vcb-kem.pyz")
        checks = self._checks(stage)
        manifest = release.make_manifest(stage, checks, False)
        (stage / "release-manifest.json").write_bytes(release.pointer_bytes(manifest))
        directory, pointer = release.publish(stage, self.output, manifest, False)
        return directory, pointer, manifest

    def _run_launcher(self, environment: dict[str, str] | None = None):
        child = os.environ.copy() if environment is None else environment.copy()
        child.pop("PYTHONPATH", None)
        child["PYTHONDONTWRITEBYTECODE"] = "1"
        return subprocess.run(
            [sys.executable, str(self.output / "vcb-kem.pyz"), "self-test"],
            cwd=self.output,
            env=child,
            capture_output=True,
            text=True,
        )

    def test_publish_is_verifiable_and_old_pointer_survives_failure(self):
        old_stage, old_manifest = self._stage(b"old archive")
        old_directory, pointer = release.publish(old_stage, self.output, old_manifest, False)
        old_pointer = pointer.read_bytes()
        archive, _ = release.verify_release(pointer, self.output)
        self.assertEqual(archive, old_directory / "vcb-kem.pyz")
        self.assertEqual(archive.read_bytes(), b"old archive")

        new_stage, new_manifest = self._stage(b"new archive")
        real_replace = release.os.replace

        def fail_pointer(source, destination):
            if Path(destination).name.startswith("current-"):
                raise OSError("injected pointer failure")
            return real_replace(source, destination)

        with patch.object(release.os, "replace", side_effect=fail_pointer):
            with self.assertRaisesRegex(OSError, "injected"):
                release.publish(new_stage, self.output, new_manifest, False)
        self.assertEqual(pointer.read_bytes(), old_pointer)
        archive, _ = release.verify_release(pointer, self.output)
        self.assertEqual(archive.read_bytes(), b"old archive")

    def test_pointer_failure_restores_the_previous_launcher(self):
        old_stage, old_manifest = self._stage(b"old archive")
        _, pointer = release.publish(old_stage, self.output, old_manifest, False)
        old_pointer = pointer.read_bytes()
        launcher_path = self.output / "vcb-kem.pyz"
        old_launcher = launcher_path.read_bytes()
        new_stage, new_manifest = self._stage(b"new archive")
        real_replace = release.os.replace

        def fail_pointer(source, destination):
            if Path(destination).name.startswith("current-"):
                raise OSError("injected pointer failure")
            return real_replace(source, destination)

        with (
            patch.object(release, "launcher_bytes", return_value=old_launcher + b"new launcher"),
            patch.object(release.os, "replace", side_effect=fail_pointer),
        ):
            with self.assertRaisesRegex(OSError, "injected"):
                release.publish(new_stage, self.output, new_manifest, False)
        self.assertEqual(pointer.read_bytes(), old_pointer)
        self.assertEqual(launcher_path.read_bytes(), old_launcher)
        archive, _ = release.verify_release(pointer, self.output)
        self.assertEqual(archive.read_bytes(), b"old archive")

    def test_legacy_launcher_and_manifest_remain_verifiable(self):
        if _native.runtime_target()["gil_disabled"]:
            self.skipTest("legacy ordinary-GIL publications are not free-threaded publications")
        real_launcher_bytes = release.launcher_bytes
        with (
            patch.object(release, "LAUNCHER_SOURCE", release.LEGACY_LAUNCHER_SOURCE),
            patch.object(
                release,
                "launcher_bytes",
                side_effect=lambda: real_launcher_bytes(release.LEGACY_LAUNCHER_SOURCE),
            ),
        ):
            stage, manifest = self._stage(b"legacy archive")
            _, pointer = release.publish(stage, self.output, manifest, False)
        archive, verified = release.verify_release(pointer, self.output)
        self.assertEqual(archive.read_bytes(), b"legacy archive")
        self.assertEqual(
            verified["files"]["launcher.py"],
            release.sha256(release.LEGACY_LAUNCHER_SOURCE.encode("utf-8")),
        )

    def test_historical_v1_release_remains_runnable_without_v2_evidence(self):
        stage, manifest = self._stage(b"historical-v1-archive")
        shutil.rmtree(stage / "evidence")
        manifest.pop("evidence_context")
        manifest["checks"] = {
            name: {"passed": True} for name in release.REQUIRED_CHECKS
        }
        manifest["files"] = {
            name: digest for name, digest in manifest["files"].items()
            if not name.startswith("evidence/")
        }
        manifest.pop("release_id")
        manifest["release_id"] = release.sha256(json.dumps(
            manifest, sort_keys=True, separators=(",", ":")
        ).encode("utf-8"))[:32]
        (stage / "release-manifest.json").write_bytes(release.pointer_bytes(manifest))
        directory = self.output / "releases" / manifest["target_id"] / manifest["release_id"]
        directory.parent.mkdir(parents=True)
        publication = release.pointer_document(
            manifest,
            directory / "release-manifest.json",
            self.output,
            _manifest_source=stage / "release-manifest.json",
        )
        os.rename(stage, directory)
        release._replace_bytes(self.output / "vcb-kem.pyz", release.launcher_bytes())
        pointer = release.pointer_path(self.output, manifest["target"])
        release._atomic_json(pointer, publication)
        with patch.object(
            release.release_evidence, "validate_candidate_reports"
        ) as semantic_validator:
            archive, verified = release.verify_release(pointer, self.output)
        semantic_validator.assert_not_called()
        self.assertEqual(archive, directory / "vcb-kem.pyz")
        self.assertEqual(archive.read_bytes(), b"historical-v1-archive")
        self.assertNotIn("evidence_context", verified)

    def test_signed_semantically_bad_reports_are_rejected_after_authentication(self):
        for name in evidence.REPORT_PATHS:
            with self.subTest(report=name):
                stage, manifest = self._stage(f"signed-bad-{name}".encode())
                relative = evidence.REPORT_PATHS[name]
                path = stage / relative
                document = json.loads(path.read_text(encoding="utf-8"))
                if name == "native_audit":
                    document["source_analysis"]["_bch_native"]["violations"] = [
                        {"kind": "injected-source-violation"}
                    ]
                elif name == "cycle_measurements":
                    document["records"].pop()
                else:
                    document["evaluations"][1]["operations"].pop()
                path.write_text(json.dumps(document), encoding="utf-8")
                digest = release.sha256(path.read_bytes())
                manifest["checks"][name]["sha256"] = digest
                manifest["files"][relative] = digest
                manifest.pop("release_id")
                manifest["release_id"] = release.sha256(json.dumps(
                    manifest, sort_keys=True, separators=(",", ":")
                ).encode("utf-8"))[:32]
                (stage / "release-manifest.json").write_bytes(
                    release.pointer_bytes(manifest)
                )
                directory = (
                    self.output / "releases" / manifest["target_id"]
                    / manifest["release_id"]
                )
                directory.parent.mkdir(parents=True, exist_ok=True)
                publication = release.pointer_document(
                    manifest,
                    directory / "release-manifest.json",
                    self.output,
                    _manifest_source=stage / "release-manifest.json",
                )
                os.rename(stage, directory)
                release._replace_bytes(
                    self.output / "vcb-kem.pyz", release.launcher_bytes()
                )
                pointer = release.pointer_path(self.output, manifest["target"])
                release._atomic_json(pointer, publication)
                self.assertEqual(evidence.validate_candidate(
                    directory,
                    manifest["checks"],
                    False,
                    expected_context=manifest["evidence_context"],
                ), manifest["evidence_context"])
                with self.assertRaises(RuntimeError):
                    release.verify_release(pointer, self.output)

    def test_launcher_is_valid_and_executes_the_selected_archive(self):
        compile(release.LAUNCHER_SOURCE, "<release-launcher>", "exec")
        with zipfile.ZipFile(io.BytesIO(release.launcher_bytes())) as archive:
            self.assertEqual(
                archive.read("__main__.py").decode("utf-8"),
                release.LAUNCHER_SOURCE,
            )
        stage, _ = self._stage(b"placeholder")
        source = stage / "application-source"
        source.mkdir()
        (source / "__main__.py").write_text("print('launcher-ok')\n", encoding="utf-8")
        zipapp.create_archive(source, stage / "vcb-kem.pyz")
        checks = self._checks(stage)
        manifest = release.make_manifest(stage, checks, False)
        (stage / "release-manifest.json").write_text(
            json.dumps(manifest, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
        )
        _, pointer = release.publish(stage, self.output, manifest, False)
        result = subprocess.run(
            [sys.executable, str(self.output / "vcb-kem.pyz"), "self-test"],
            cwd=self.output,
            capture_output=True,
            text=True,
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), "launcher-ok")

    def test_root_launcher_executes_only_the_authenticated_snapshot(self):
        directory, _, manifest = self._publish_application(
            "import json,sys\n"
            "print(json.dumps({'archive':sys.argv[0], 'main':__file__}))\n"
        )
        result = self._run_launcher()
        self.assertEqual(result.returncode, 0, result.stderr)
        executed = json.loads(result.stdout)
        snapshot = Path(executed["archive"]).resolve()
        original = directory / "vcb-kem.pyz"
        self.assertNotEqual(snapshot, original)
        self.assertEqual(Path(executed["main"]).resolve(), snapshot / "__main__.py")
        self.assertEqual(
            snapshot.parent.name,
            release.sha256((directory / "release-manifest.json").read_bytes()),
        )
        self.assertEqual(trusted.verify_trusted_file(snapshot), snapshot)
        self.assertEqual(snapshot.read_bytes(), original.read_bytes())
        for native in manifest["native_manifests"].values():
            copied = snapshot.parent / native["binary"]["filename"]
            self.assertEqual(trusted.verify_trusted_file(copied), copied)
            self.assertEqual(release.sha256(copied.read_bytes()), native["binary"]["sha256"])

    def test_launcher_rejects_tampered_application_before_execution(self):
        stage, _ = self._stage(b"placeholder")
        source = stage / "application-source"
        source.mkdir()
        (source / "__main__.py").write_text("print('original-application')\n", encoding="utf-8")
        (source / "payload.py").write_text("VALUE = 'unchanged'\n", encoding="utf-8")
        zipapp.create_archive(source, stage / "vcb-kem.pyz")
        checks = self._checks(stage)
        manifest = release.make_manifest(stage, checks, False)
        (stage / "release-manifest.json").write_text(
            json.dumps(manifest, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
        )
        directory, _ = release.publish(stage, self.output, manifest, False)
        application = directory / "vcb-kem.pyz"
        with zipfile.ZipFile(application) as archive:
            original_main = archive.read("__main__.py")
            original_payload = archive.read("payload.py")

        unchanged = {
            path: path.read_bytes()
            for path in self.output.rglob("*")
            if path.is_file() and path != application
        }
        tamper_flag = self.root / "tamper-executed"
        tampered_source = (
            "from pathlib import Path\n"
            f"Path({str(tamper_flag)!r}).write_text('executed', encoding='utf-8')\n"
        )
        temporary = application.with_suffix(".tampered.tmp")
        with (
            zipfile.ZipFile(application) as original,
            zipfile.ZipFile(temporary, "w") as tampered,
        ):
            for info in original.infolist():
                content = original.read(info.filename)
                if info.filename == "__main__.py":
                    content = tampered_source.encode("utf-8")
                tampered.writestr(info, content)
        os.replace(temporary, application)

        environment = os.environ.copy()
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        result = subprocess.run(
            [sys.executable, str(self.output / "vcb-kem.pyz"), "self-test"],
            cwd=self.output,
            env=environment,
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("release execution file hash mismatch: vcb-kem.pyz", result.stderr)
        self.assertFalse(tamper_flag.exists(), "tampered __main__.py was executed")
        for path, content in unchanged.items():
            self.assertEqual(path.read_bytes(), content, str(path))
        with zipfile.ZipFile(application) as archive:
            self.assertNotEqual(archive.read("__main__.py"), original_main)
            self.assertEqual(archive.read("payload.py"), original_payload)

    def test_coordinated_application_manifest_and_pointer_replacement_is_rejected(self):
        directory, pointer, _ = self._publish_application("print('original-application')\n")
        tamper_flag = self.root / "coordinated-tamper-executed"
        attacker = self.root / "attacker-source"
        attacker.mkdir()
        (attacker / "__main__.py").write_text(
            "from pathlib import Path\n"
            f"Path({str(tamper_flag)!r}).write_text('executed', encoding='utf-8')\n",
            encoding="utf-8",
        )
        malicious = self.root / "malicious.pyz"
        zipapp.create_archive(attacker, malicious)
        application = directory / "vcb-kem.pyz"
        application.write_bytes(malicious.read_bytes())
        manifest_path = directory / "release-manifest.json"
        manifest = json.loads(manifest_path.read_bytes())
        manifest["files"]["vcb-kem.pyz"] = release.sha256(application.read_bytes())
        manifest_path.write_bytes(release.pointer_bytes(manifest))
        document = json.loads(pointer.read_bytes())
        document["manifest_sha256"] = release.sha256(manifest_path.read_bytes())
        pointer.write_bytes(release.pointer_bytes(document))

        result = self._run_launcher()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("signed bytes", result.stderr)
        self.assertFalse(tamper_flag.exists(), "coordinated replacement executed")

    def test_pointer_tampering_and_duplicate_keys_are_rejected(self):
        tamper_flag = self.root / "pointer-tamper-executed"
        _, pointer, _ = self._publish_application(
            "from pathlib import Path\n"
            f"Path({str(tamper_flag)!r}).write_text('executed', encoding='utf-8')\n"
        )
        signed = pointer.read_bytes()
        document = json.loads(signed)
        document["manifest_sha256"] = "00" * 32
        pointer.write_bytes(release.pointer_bytes(document))
        result = self._run_launcher()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("pointer SHA-256 differs from signed bytes", result.stderr)
        self.assertFalse(tamper_flag.exists())

        pointer.write_bytes(signed[:-2] + b',"target_id":"duplicate"}\n')
        result = self._run_launcher()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("duplicate JSON object key", result.stderr)
        self.assertFalse(tamper_flag.exists())

    def test_missing_and_wrong_trust_fail_closed(self):
        tamper_flag = self.root / "wrong-trust-executed"
        self._publish_application(
            "from pathlib import Path\n"
            f"Path({str(tamper_flag)!r}).write_text('executed', encoding='utf-8')\n"
        )
        environment = os.environ.copy()
        environment.pop("VCB_RELEASE_TRUST_ANCHOR")
        result = self._run_launcher(environment)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("VCB_RELEASE_TRUST_ANCHOR is required", result.stderr)
        self.assertFalse(tamper_flag.exists())

        wrong_directory = trusted.create_trusted_directory(self.root / "wrong-trust")
        wrong_trust = wrong_directory / "release-keys.json"
        wrong_trust.write_bytes(signing.canonical_json({
            "schema": signing.TRUST_SCHEMA,
            "keys": {
                "local-test-identity": {
                    "algorithm": signing.ALGORITHM,
                    "public_key_spki_der_base64": base64.b64encode(
                        self.public_keys["other-local-test-identity"]
                    ).decode("ascii"),
                },
            },
        }))
        environment["VCB_RELEASE_TRUST_ANCHOR"] = str(wrong_trust)
        result = self._run_launcher(environment)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("verification failed", result.stderr)
        self.assertFalse(tamper_flag.exists())

    def test_snapshot_executes_verified_bytes_after_original_application_is_replaced(self):
        directory, pointer, manifest = self._publish_application(
            "import json,sys\n"
            "print(json.dumps({'archive':sys.argv[0], 'main':__file__}))\n"
        )
        application = directory / "vcb-kem.pyz"
        original = application.read_bytes()
        tamper_flag = self.root / "post-verify-tamper-executed"
        attacker = self.root / "post-verify-attacker"
        attacker.mkdir()
        (attacker / "__main__.py").write_text(
            "from pathlib import Path\n"
            f"Path({str(tamper_flag)!r}).write_text('executed', encoding='utf-8')\n",
            encoding="utf-8",
        )
        malicious = self.root / "post-verify-malicious.pyz"
        zipapp.create_archive(attacker, malicious)

        snapshot, verified = release.prepare_release(
            pointer,
            self.output,
            _after_verify=lambda: application.write_bytes(malicious.read_bytes()),
        )
        self.assertEqual(application.read_bytes(), malicious.read_bytes())
        self.assertNotEqual(snapshot, application)
        self.assertEqual(
            snapshot.parent.name,
            release.sha256((directory / "release-manifest.json").read_bytes()),
        )
        self.assertEqual(trusted.verify_trusted_directory(snapshot.parent), snapshot.parent)
        self.assertEqual(release.sha256(snapshot.read_bytes()), release.sha256(original))
        for native in verified["native_manifests"].values():
            copied = snapshot.parent / native["binary"]["filename"]
            self.assertEqual(release.sha256(copied.read_bytes()), native["binary"]["sha256"])
            self.assertEqual(
                native["binary"]["sha256"], verified["files"][native["binary"]["filename"]]
            )
        self.assertEqual(verified["target"], manifest["target"])

        result = subprocess.run(
            [sys.executable, str(snapshot), "self-test"],
            cwd=self.output,
            capture_output=True,
            text=True,
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        executed = json.loads(result.stdout)
        self.assertEqual(Path(executed["archive"]).resolve(), snapshot)
        self.assertEqual(Path(executed["main"]).resolve(), snapshot / "__main__.py")
        self.assertFalse(tamper_flag.exists(), "post-verification replacement executed")

    def test_non_build_publish_requires_signing_before_moving_stage(self):
        stage, manifest = self._stage(b"unsigned")
        destination = (
            self.output / "releases" / manifest["target_id"] / manifest["release_id"]
        )
        with patch.dict(os.environ, {"VCB_RELEASE_SIGNING_KEY": ""}):
            with self.assertRaisesRegex(signing.ReleaseSigningError, "required"):
                release.publish(stage, self.output, manifest, False)
        self.assertTrue(stage.is_dir())
        self.assertFalse(destination.exists())
        self.assertFalse(release.pointer_path(self.output).exists())

    def test_failure_preserves_evidence_and_does_not_replace_the_current_pointer(self):
        from scripts import build as build_script

        pointer = release.pointer_path(self.output)
        self.output.mkdir(parents=True, exist_ok=True)
        pointer.write_bytes(b"previous-release-pointer")

        def prepare(stage, compiler):
            (stage / "logs").mkdir()
            (stage / "logs" / "unit-tests.txt").write_text("test log", encoding="utf-8")
            (stage / "evidence").mkdir()
            (stage / "evidence" / "native-audit.json").write_text('{"passed": false}', encoding="utf-8")

        with (
            patch.object(build_script, "_prepare", side_effect=prepare),
            patch.object(build_script, "_verify", side_effect=RuntimeError("injected audit failure")),
            patch.object(build_script, "publish") as publish,
        ):
            with self.assertRaisesRegex(RuntimeError, "injected audit failure"):
                build_script.build(self.output, None, False)
        publish.assert_not_called()
        self.assertEqual(pointer.read_bytes(), b"previous-release-pointer")
        failures = list((self.output / "failures").iterdir())
        self.assertEqual(len(failures), 1)
        candidate = failures[0] / "candidate"
        self.assertTrue((candidate / "logs" / "unit-tests.txt").is_file())
        self.assertTrue((candidate / "evidence" / "native-audit.json").is_file())
        failure = json.loads((failures[0] / "failure.json").read_text(encoding="utf-8"))
        self.assertEqual(failure["phase"], "verification")
        self.assertTrue(failure["pointer_unchanged"])
        self.assertFalse(any((self.output / ".staging").glob(".release-*")))

    def _prepare_application(self, stage: Path, source: str) -> None:
        application_source = stage / "source"
        application_source.mkdir()
        (application_source / "__main__.py").write_text(source, encoding="utf-8")
        zipapp.create_archive(application_source, stage / "vcb-kem.pyz")
        (stage / "launcher.py").write_bytes(release.LAUNCHER_SOURCE.encode("utf-8"))
        target = _native.runtime_target()
        for module in ("_bch_native", "_pke_native"):
            filename = f"{module}{target['ext_suffix']}"
            binary = f"binary-{module}".encode()
            source = f"/* {module} test source */\n".encode()
            source_path = stage / "workspace" / "src" / "vcb_kem" / f"{module}.c"
            source_path.parent.mkdir(parents=True, exist_ok=True)
            source_path.write_bytes(source)
            (stage / filename).write_bytes(binary)
            (stage / f"{module}.json").write_text(json.dumps({
                "schema": "vcb-native-build-v1",
                "module": module,
                "target": target,
                "python_sha256": "a" * 64,
                "source": {
                    "path": f"src/vcb_kem/{module}.c",
                    "name": f"{module}.c",
                    "sha256": _native.sha256(source),
                },
                "binary": {"filename": filename, "sha256": _native.sha256(binary)},
                "compiler": {"family": "test", "argv": ["test-compiler"]},
            }), encoding="utf-8")

    def _old_pointer(self) -> bytes:
        old_stage, old_manifest = self._stage(b"old archive")
        _, pointer = release.publish(old_stage, self.output, old_manifest, False)
        return pointer.read_bytes()

    def test_candidate_launcher_failure_preserves_old_pointer_and_candidate(self):
        from scripts import build as build_script

        old_pointer = self._old_pointer()
        with (
            patch.object(
                build_script,
                "_prepare",
                side_effect=lambda stage, compiler: self._prepare_application(
                    stage, "raise SystemExit('injected launcher self-test failure')\n"
                ),
            ),
            patch.object(
                build_script, "_verify",
                side_effect=lambda stage, build_only: self._checks(stage, build_only),
            ),
            patch.object(build_script, "publish") as publish,
        ):
            with self.assertRaisesRegex(RuntimeError, "command failed"):
                build_script.build(self.output, None, False)
        publish.assert_not_called()
        pointer = release.pointer_path(self.output)
        self.assertEqual(pointer.read_bytes(), old_pointer)
        archive, _ = release.verify_release(pointer, self.output)
        self.assertEqual(archive.read_bytes(), b"old archive")
        failures = list((self.output / "failures").iterdir())
        self.assertEqual(len(failures), 1)
        failure = json.loads((failures[0] / "failure.json").read_text(encoding="utf-8"))
        self.assertFalse(failure["passed"])
        self.assertTrue(failure["pointer_unchanged"])
        self.assertEqual(failure["phase"], "candidate-launcher-self-test")
        candidates = list(failures[0].rglob("vcb-kem.pyz"))
        self.assertEqual(len(candidates), 1)
        with zipfile.ZipFile(candidates[0]) as application:
            self.assertIn("injected launcher self-test failure", application.read("__main__.py").decode())
        self.assertEqual(len(list(failures[0].rglob("_bch_native.json"))), 1)
        self.assertEqual(len(list(failures[0].rglob("_pke_native.json"))), 1)

    def test_candidate_release_verification_failure_happens_before_publish(self):
        from scripts import build as build_script

        old_pointer = self._old_pointer()
        with (
            patch.object(
                build_script,
                "_prepare",
                side_effect=lambda stage, compiler: self._prepare_application(
                    stage, "print('candidate-self-test-ok')\n"
                ),
            ),
            patch.object(
                build_script, "_verify",
                side_effect=lambda stage, build_only: self._checks(stage, build_only),
            ),
            patch.object(
                build_script,
                "verify_release",
                side_effect=RuntimeError("injected candidate verification failure"),
            ),
            patch.object(build_script, "publish") as publish,
        ):
            with self.assertRaisesRegex(RuntimeError, "injected candidate verification failure"):
                build_script.build(self.output, None, False)
        publish.assert_not_called()
        self.assertEqual(release.pointer_path(self.output).read_bytes(), old_pointer)
        archive, _ = release.verify_release(release.pointer_path(self.output), self.output)
        self.assertEqual(archive.read_bytes(), b"old archive")

    def test_build_publishes_the_verified_candidate(self):
        from scripts import build as build_script

        with (
            patch.object(
                build_script,
                "_prepare",
                side_effect=lambda stage, compiler: self._prepare_application(
                    stage, "print('verified-candidate-self-test')\n"
                ),
            ),
            patch.object(
                build_script, "_verify",
                side_effect=lambda stage, build_only: self._checks(stage, build_only),
            ),
        ):
            summary = build_script.build(self.output, None, False)
        pointer = release.pointer_path(self.output)
        archive, manifest = release.verify_release(pointer, self.output)
        self.assertTrue(summary["release_published"])
        self.assertEqual(summary["pointer"], str(pointer))
        self.assertEqual(summary["archive"], str(archive))
        self.assertEqual(
            summary["manifest_sha256"],
            _native.sha256(Path(summary["manifest"]).read_bytes()),
        )
        self.assertEqual(manifest["checks"], summary["checks"])
        self.assertEqual(manifest["evidence_context"]["run_id"], summary["run_id"])
        result = subprocess.run(
            [sys.executable, str(self.output / "vcb-kem.pyz"), "self-test"],
            capture_output=True,
            text=True,
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), "verified-candidate-self-test")
        self.assertFalse(any((self.output / ".staging").glob(".release-*")))

    def test_test_environment_scopes_explicit_asan_options(self):
        from scripts import build as build_script

        with patch.dict(build_script.os.environ, {
            "ASAN_OPTIONS": "detect_leaks=0:halt_on_error=1",
            "VCB_TEST_ASAN_OPTIONS": "detect_leaks=1:halt_on_error=1",
        }, clear=True):
            environment = build_script._environment(Path("stage"))
        self.assertEqual(environment["ASAN_OPTIONS"], "detect_leaks=1:halt_on_error=1")
        self.assertNotIn("VCB_TEST_ASAN_OPTIONS", environment)
        with patch.dict(build_script.os.environ, {
            "ASAN_OPTIONS": "detect_leaks=0:halt_on_error=1",
        }, clear=True):
            environment = build_script._environment(Path("stage"))
        self.assertEqual(environment["ASAN_OPTIONS"], "detect_leaks=0:halt_on_error=1")
        with patch.dict(build_script.os.environ, {"VCB_TEST_ASAN_OPTIONS": ""}, clear=True):
            with self.assertRaisesRegex(RuntimeError, "must not be empty"):
                build_script._environment(Path("stage"))

    def test_test_environment_scopes_explicit_test_preload(self):
        from scripts import build as build_script

        library = "/usr/lib/gcc/aarch64-linux-gnu/14/libasan.so"
        with (
            patch.object(build_script.sys, "platform", "linux"),
            patch.object(build_script.Path, "is_file", return_value=True),
            patch.dict(build_script.os.environ, {"VCB_TEST_LD_PRELOAD": library}, clear=True),
        ):
            environment = build_script._environment(Path("stage"))
        self.assertEqual(environment["LD_PRELOAD"], library)
        self.assertNotIn("VCB_TEST_LD_PRELOAD", environment)
        with (
            patch.object(build_script.sys, "platform", "linux"),
            patch.object(build_script.Path, "is_file", return_value=True),
            patch.dict(build_script.os.environ, {"VCB_TEST_LD_PRELOAD": library, "LD_PRELOAD": library}, clear=True),
        ):
            self.assertEqual(build_script._environment(Path("stage"))["LD_PRELOAD"], library)
        with (
            patch.object(build_script.sys, "platform", "linux"),
            patch.object(build_script.Path, "is_file", return_value=True),
            patch.dict(build_script.os.environ, {"VCB_TEST_LD_PRELOAD": library, "LD_PRELOAD": "/different/library.so"}, clear=True),
        ):
            with self.assertRaisesRegex(RuntimeError, "must match"):
                build_script._environment(Path("stage"))
        with (
            patch.object(build_script.sys, "platform", "linux"),
            patch.object(build_script.Path, "is_file", return_value=False),
            patch.dict(build_script.os.environ, {"VCB_TEST_LD_PRELOAD": library}, clear=True),
        ):
            with self.assertRaisesRegex(RuntimeError, "does not exist"):
                build_script._environment(Path("stage"))
        with (
            patch.object(build_script.sys, "platform", "darwin"),
            patch.dict(build_script.os.environ, {"VCB_TEST_LD_PRELOAD": library}, clear=True),
        ):
            with self.assertRaisesRegex(RuntimeError, "only for Linux"):
                build_script._environment(Path("stage"))
        with (
            patch.object(build_script.sys, "platform", "linux"),
            patch.dict(build_script.os.environ, {"VCB_TEST_LD_PRELOAD": ""}, clear=True),
        ):
            with self.assertRaisesRegex(RuntimeError, "absolute library"):
                build_script._environment(Path("stage"))

    def test_unverified_and_escaping_releases_are_rejected(self):
        stage = self.output / ".staging" / "unverified"
        stage.mkdir(parents=True)
        (stage / "vcb-kem.pyz").write_bytes(b"archive")
        target = _native.runtime_target()
        for module in ("_bch_native", "_pke_native"):
            (stage / f"{module}.json").write_text(json.dumps({
                "schema": "vcb-native-build-v1",
                "target": target,
                "python_sha256": "source",
            }), encoding="utf-8")
        checks = {name: {"passed": name != "native_audit"} for name in release.REQUIRED_CHECKS}
        with self.assertRaisesRegex(RuntimeError, "native_audit"):
            release.make_manifest(stage, checks, False)

        self.output.mkdir(exist_ok=True)
        pointer = self.output / "bad-pointer.json"
        pointer.write_text(json.dumps({
            "schema": release.POINTER_SCHEMA,
            "target_id": release.target_id(),
            "manifest": "../outside/release-manifest.json",
            "manifest_sha256": "00",
            "launcher_sha256": release.sha256(release.launcher_bytes()),
        }), encoding="utf-8")
        with self.assertRaisesRegex(RuntimeError, "unsafe"):
            release.verify_release(pointer, self.output)

    def test_build_only_never_becomes_a_release(self):
        stage, manifest = self._stage(b"baseline")
        build_only = release.make_manifest(stage, self._checks(stage, True), True)
        self.assertEqual(build_only["status"], "build-only-not-a-release")
        (stage / "release-manifest.json").write_text(
            json.dumps(build_only, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
        )
        directory, summary = release.publish(stage, self.output, build_only, True)
        self.assertFalse(json.loads(summary.read_text())["release_published"])
        self.assertTrue((directory / "vcb-kem.pyz").is_file())
        self.assertFalse(release.pointer_path(self.output).exists())


class IsolatedArchiveTests(unittest.TestCase):
    def _archive(self, root: Path) -> Path:
        source = root / "source"
        package = Path(bch.__file__).resolve().parent
        shutil.copytree(
            package,
            source / "vcb_kem",
            ignore=shutil.ignore_patterns("__pycache__", "*.pyc", "*.pyd", "*.so", "*.pdb"),
        )
        for wrapper, module in ((bch, "_bch_native"), (pke, "_pke_native")):
            native = Path(wrapper._native_module().__file__)
            shutil.copy2(native, root / native.name)
            shutil.copy2(package / f"{module}.json", root / f"{module}.json")
        archive = root / "application.pyz"
        zipapp.create_archive(source, archive, main="vcb_kem.cli:main")
        return archive

    def test_archive_uses_its_loader_location_not_sys_path_zero(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            archive = self._archive(root)
            code = (
                "import json,sys;sys.path.insert(0,sys.argv[1]);"
                "from vcb_kem import bch,pke;sys.path[0]=sys.argv[2];"
                "from vcb_kem._native import native_metadata;"
                "assert len(bch.encode_block(bytes(16)))==252;"
                "assert len(pke.derive_key(bytes(32),bytes(1576)))==32;"
                "print(json.dumps([[bch._native_module().__file__,native_metadata(bch._native_module())],"
                "[pke._native_module().__file__,native_metadata(pke._native_module())]]))"
            )
            environment = os.environ.copy()
            environment.pop("PYTHONPATH", None)
            environment["PYTHONDONTWRITEBYTECODE"] = "1"
            environment["LOCALAPPDATA"] = str(root / "local-app-data")
            environment["HOME"] = str(root)
            result = subprocess.run(
                [sys.executable, "-c", code, str(archive), str(root)],
                cwd=root,
                env=environment,
                capture_output=True,
                text=True,
            )
            self.assertEqual(result.returncode, 0, result.stderr)
            loaded = json.loads(result.stdout)
            self.assertEqual(len(loaded), 2)
            for module, (module_file, metadata) in zip(("_bch_native", "_pke_native"), loaded):
                binary = metadata["loaded_binary"]
                path = Path(binary["path"]).resolve()
                expected = json.loads((root / f"{module}.json").read_bytes())
                self.assertEqual(Path(module_file).resolve(), path)
                self.assertEqual(binary["source"], "verified-per-user-copy")
                self.assertEqual(binary["sha256"], expected["binary"]["sha256"])
                self.assertEqual(release.sha256(path.read_bytes()), expected["binary"]["sha256"])
                self.assertEqual(metadata["manifest_sha256"], release.sha256((root / f"{module}.json").read_bytes()))
                self.assertEqual(metadata["target"], expected["target"])
                self.assertEqual(metadata["target"], _native.runtime_target())
                self.assertEqual(path.name, expected["binary"]["filename"])
                self.assertEqual(
                    path.parent.name,
                    f"{module}-{expected['python_sha256'][:16]}-{expected['binary']['sha256']}",
                )

    def test_archive_rejects_a_mixed_binary_and_outdated_python(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            archive = self._archive(root)
            pke_native = next(root.glob("_pke_native*.pyd"), None)
            if pke_native is None:
                pke_native = next(root.glob("_pke_native*.so"))
            bch_native = next(root.glob("_bch_native*.pyd"), None)
            if bch_native is None:
                bch_native = next(root.glob("_bch_native*.so"))
            shutil.copy2(bch_native, pke_native)
            result = subprocess.run(
                [sys.executable, str(archive), "self-test"],
                cwd=root,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("native binary hash mismatch", result.stderr)

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / "source"
            package = Path(bch.__file__).resolve().parent
            shutil.copytree(
                package,
                source / "vcb_kem",
                ignore=shutil.ignore_patterns("__pycache__", "*.pyc", "*.pyd", "*.so", "*.pdb"),
            )
            for wrapper, module in ((bch, "_bch_native"), (pke, "_pke_native")):
                native = Path(wrapper._native_module().__file__)
                shutil.copy2(native, root / native.name)
                shutil.copy2(package / f"{module}.json", root / f"{module}.json")
            with (source / "vcb_kem" / "pke.py").open("a", encoding="utf-8") as stream:
                stream.write("\n")
            archive = root / "outdated.pyz"
            zipapp.create_archive(source, archive, main="vcb_kem.cli:main")
            result = subprocess.run(
                [sys.executable, str(archive), "self-test"],
                cwd=root,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("native Python source binding mismatch", result.stderr)


if __name__ == "__main__":
    unittest.main()
