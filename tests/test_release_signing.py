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

from scripts import release, release_signing as signing
from vcb_kem import _trusted_directory as trusted


class ReleaseSigningTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.openssl = shutil.which("openssl")
        if cls.openssl is None:
            raise unittest.SkipTest("OpenSSL is required for real local signing tests")
        cls.identity_temp = tempfile.TemporaryDirectory()
        identity_root = Path(cls.identity_temp.name)
        cls.private_keys = {}
        cls.public_keys = {}
        for name in ("local-test-identity", "other-local-test-identity"):
            private_key = identity_root / f"{name}.pem"
            public_key = identity_root / f"{name}.der"
            generated = subprocess.run(
                [
                    cls.openssl,
                    "genpkey",
                    "-algorithm",
                    "RSA",
                    "-pkeyopt",
                    "rsa_keygen_bits:2048",
                    "-out",
                    str(private_key),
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
                    str(private_key),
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
            cls.private_keys[name] = private_key
            cls.public_keys[name] = public_key.read_bytes()

    @classmethod
    def tearDownClass(cls):
        cls.identity_temp.cleanup()

    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)
        self.release_root = self.root / "dist"
        self.release_root.mkdir()
        self.manifest = self.release_root / "release-manifest.json"
        self.manifest.write_bytes(
            b'{"schema":"vcb-release-manifest-v1","status":"local-test","value":"original"}\n'
        )
        self.signature = self.release_root / "release-manifest.sig.json"
        self.trust = self.root / "trusted-configuration" / "release-keys.json"
        self._write_trust(self.trust)

    def tearDown(self):
        self.temporary.cleanup()

    def _write_trust(
        self,
        path: Path,
        *,
        key_id: str = "local-test-identity",
        public_key: bytes | None = None,
        algorithm: str = signing.ALGORITHM,
        canonical: bool = True,
    ) -> None:
        document = {
            "schema": signing.TRUST_SCHEMA,
            "keys": {
                key_id: {
                    "algorithm": algorithm,
                    "public_key_spki_der_base64": base64.b64encode(
                        self.public_keys["local-test-identity"] if public_key is None else public_key
                    ).decode("ascii"),
                },
            },
        }
        if not path.parent.exists():
            trusted.create_trusted_directory(path.parent)
        if canonical:
            path.write_bytes(signing.canonical_json(document))
        else:
            path.write_text(json.dumps(document, indent=2), encoding="utf-8")

    def _write_lifecycle_trust(
        self,
        path: Path,
        generation: int,
        statuses: dict[str, str],
    ) -> None:
        document = {
            "schema": signing.LIFECYCLE_TRUST_SCHEMA,
            "generation": generation,
            "keys": {
                key_id: {
                    "algorithm": signing.ALGORITHM,
                    "public_key_spki_der_base64": base64.b64encode(
                        self.public_keys[key_id]
                    ).decode("ascii"),
                    "status": status,
                }
                for key_id, status in statuses.items()
            },
        }
        if not path.parent.exists():
            trusted.create_trusted_directory(path.parent)
        path.write_bytes(signing.canonical_json(document))

    def _sign(
        self,
        *,
        identity: str = "local-test-identity",
        key_id: str | None = None,
        destination: Path | None = None,
    ) -> Path:
        return signing.sign_release_manifest(
            self.manifest,
            self.private_keys[identity],
            identity if key_id is None else key_id,
            self.signature if destination is None else destination,
            openssl=self.openssl,
        )

    def _envelope(self) -> tuple[dict, dict, bytes]:
        envelope = json.loads(self.signature.read_bytes())
        payload_bytes = base64.b64decode(envelope["payload"], validate=True)
        return envelope, json.loads(payload_bytes), payload_bytes

    def _raw_sign(self, payload: bytes, identity: str = "local-test-identity") -> bytes:
        completed = subprocess.run(
            [
                self.openssl,
                "dgst",
                "-sha256",
                "-sign",
                str(self.private_keys[identity]),
            ],
            input=payload,
            capture_output=True,
            check=False,
            timeout=60,
        )
        self.assertEqual(completed.returncode, 0, completed.stderr.decode(errors="replace"))
        return completed.stdout

    def _replace_signature(self, payload: bytes, signature: bytes) -> None:
        self.signature.write_bytes(signing.canonical_json({
            "schema": signing.SIGNATURE_SCHEMA,
            "payload": base64.b64encode(payload).decode("ascii"),
            "signature": base64.b64encode(signature).decode("ascii"),
        }))

    def _verify(self, *, trust: Path | None = None):
        return signing.verify_release_manifest(
            self.manifest,
            self.signature,
            self.trust if trust is None else trust,
            self.release_root,
        )

    def test_real_signature_verifies_and_binds_exact_manifest_bytes(self):
        self._sign()
        payload = self._verify()
        self.assertEqual(payload["schema"], signing.PAYLOAD_SCHEMA)
        self.assertEqual(payload["algorithm"], signing.ALGORITHM)
        self.assertEqual(payload["key_id"], "local-test-identity")
        self.assertEqual(payload["manifest_bytes"], len(self.manifest.read_bytes()))
        self.assertEqual(
            payload["manifest_sha256"],
            hashlib.sha256(self.manifest.read_bytes()).hexdigest(),
        )

    def test_one_byte_manifest_tampering_fails(self):
        self._sign()
        raw = bytearray(self.manifest.read_bytes())
        offset = raw.index(b"original")
        raw[offset] ^= 1
        self.manifest.write_bytes(raw)
        with self.assertRaisesRegex(signing.ReleaseSigningError, "SHA-256 differs"):
            self._verify()

    def test_wrong_public_key_fails_real_rsa_verification(self):
        self._sign()
        self._write_trust(
            self.trust,
            public_key=self.public_keys["other-local-test-identity"],
        )
        with self.assertRaisesRegex(signing.ReleaseSigningError, "verification failed"):
            self._verify()

    def test_unknown_attacker_key_is_not_a_fallback_trust_anchor(self):
        self._sign(
            identity="other-local-test-identity",
            key_id="other-local-test-identity",
        )
        with self.assertRaisesRegex(signing.ReleaseSigningError, "not trusted"):
            self._verify()

    def test_public_key_embedded_in_signature_envelope_is_rejected(self):
        self._sign()
        envelope, _, _ = self._envelope()
        envelope["public_key_spki_der_base64"] = base64.b64encode(
            self.public_keys["other-local-test-identity"]
        ).decode("ascii")
        self.signature.write_bytes(signing.canonical_json(envelope))
        with self.assertRaisesRegex(signing.ReleaseSigningError, "envelope fields"):
            self._verify()

    def test_trust_anchor_inside_release_is_rejected(self):
        self._sign()
        internal_trust = self.release_root / "attacker-controlled-trust.json"
        self._write_trust(internal_trust)
        with self.assertRaisesRegex(signing.ReleaseSigningError, "outside the release root"):
            self._verify(trust=internal_trust)

    def test_signed_algorithm_substitution_fails_despite_valid_rsa_signature(self):
        self._sign()
        _, payload, _ = self._envelope()
        payload["algorithm"] = "RSA-PSS-SHA256"
        payload_bytes = signing.canonical_json(payload)
        self._replace_signature(payload_bytes, self._raw_sign(payload_bytes))
        with self.assertRaisesRegex(signing.ReleaseSigningError, "unsupported release signature algorithm"):
            self._verify()

    def test_trust_algorithm_substitution_fails(self):
        self._sign()
        self._write_trust(self.trust, algorithm="RSA-PSS-SHA256")
        with self.assertRaisesRegex(signing.ReleaseSigningError, "unsupported trusted key algorithm"):
            self._verify()

    def test_noncanonical_and_malformed_signature_formats_fail(self):
        self._sign()
        original = self.signature.read_bytes()
        envelope, _, _ = self._envelope()
        cases = {
            "trailing newline": original + b"\n",
            "pretty JSON": json.dumps(envelope, indent=2).encode("utf-8"),
            "invalid base64": signing.canonical_json(envelope | {"signature": "***"}),
            "duplicate key": original[:-1] + b',"schema":"duplicate"}',
        }
        for name, raw in cases.items():
            with self.subTest(name=name):
                self.signature.write_bytes(raw)
                with self.assertRaises(signing.ReleaseSigningError):
                    self._verify()

    def test_truncated_signature_and_noncanonical_base64_fail(self):
        self._sign()
        envelope, _, _ = self._envelope()
        signature = base64.b64decode(envelope["signature"], validate=True)
        truncated = signing.canonical_json(envelope | {
            "signature": base64.b64encode(signature[:-1]).decode("ascii"),
        })
        noncanonical = signing.canonical_json(envelope | {
            "signature": envelope["signature"] + "\n",
        })
        for raw in (truncated, noncanonical):
            with self.subTest():
                self.signature.write_bytes(raw)
                with self.assertRaises(signing.ReleaseSigningError):
                    self._verify()

    def test_invalid_spki_der_and_noncanonical_trust_fail(self):
        self._sign()
        invalid_der = self.root / "invalid-der" / "trust.json"
        self._write_trust(
            invalid_der,
            public_key=self.public_keys["local-test-identity"] + b"\x00",
        )
        with self.assertRaisesRegex(signing.ReleaseSigningError, "DER"):
            self._verify(trust=invalid_der)
        noncanonical = self.root / "noncanonical" / "trust.json"
        self._write_trust(noncanonical, canonical=False)
        with self.assertRaisesRegex(signing.ReleaseSigningError, "canonical JSON"):
            self._verify(trust=noncanonical)

    def test_lifecycle_trust_rotates_and_revokes_real_signing_keys(self):
        self._sign()
        self._write_lifecycle_trust(self.trust, 1, {
            "local-test-identity": "active",
            "other-local-test-identity": "active",
        })
        self.assertEqual(self._verify()["key_id"], "local-test-identity")
        policy = signing.load_trust_policy(self.trust, release_root=self.release_root)
        self.assertEqual(policy["generation"], 1)
        self.assertEqual(set(policy["active_keys"]), {
            "local-test-identity",
            "other-local-test-identity",
        })

        self._write_lifecycle_trust(self.trust, 2, {
            "local-test-identity": "revoked",
            "other-local-test-identity": "active",
        })
        with self.assertRaisesRegex(signing.ReleaseSigningError, "revoked"):
            self._verify()
        self.signature.unlink()
        self._sign(identity="other-local-test-identity")
        self.assertEqual(self._verify()["key_id"], "other-local-test-identity")

    def test_lifecycle_trust_rejects_invalid_states_and_generations(self):
        self._sign()
        cases = (
            (True, {"local-test-identity": "active"}, "generation"),
            (1, {"local-test-identity": "retired"}, "status"),
            (1, {"local-test-identity": "revoked"}, "active key"),
            (1, {
                "local-test-identity": "active",
                "other-local-test-identity": "active",
            }, None),
        )
        for index, (generation, statuses, expected) in enumerate(cases):
            with self.subTest(expected=expected):
                path = self.root / f"lifecycle-invalid-{index}" / "trust.json"
                if expected is None:
                    document = {
                        "schema": signing.LIFECYCLE_TRUST_SCHEMA,
                        "generation": generation,
                        "keys": {
                            key_id: {
                                "algorithm": signing.ALGORITHM,
                                "public_key_spki_der_base64": base64.b64encode(
                                    self.public_keys["local-test-identity"]
                                ).decode("ascii"),
                                "status": status,
                            }
                            for key_id, status in statuses.items()
                        },
                    }
                    trusted.create_trusted_directory(path.parent)
                    path.write_bytes(signing.canonical_json(document))
                    expected = "duplicate trusted public key"
                else:
                    self._write_lifecycle_trust(path, generation, statuses)
                with self.assertRaisesRegex(signing.ReleaseSigningError, expected):
                    self._verify(trust=path)

    def test_publication_signature_binds_exact_pointer_and_manifest_bytes(self):
        pointer = self.release_root / "current-test.json"
        pointer_raw = b'{"schema":"vcb-release-pointer-v1","target_id":"original"}\n'
        pointer.write_bytes(pointer_raw)
        signing.sign_release_publication(
            self.manifest,
            pointer_raw,
            self.private_keys["local-test-identity"],
            "local-test-identity",
            self.signature,
            openssl=self.openssl,
        )
        authenticated = signing.verify_release_publication(
            pointer, self.manifest, self.signature, self.trust, self.release_root
        )
        self.assertEqual(authenticated["pointer_bytes"], pointer_raw)
        self.assertEqual(authenticated["manifest_bytes"], self.manifest.read_bytes())
        self.assertEqual(
            authenticated["payload"]["schema"], signing.PUBLICATION_PAYLOAD_SCHEMA
        )

        pointer.write_bytes(pointer_raw.replace(b"original", b"modified"))
        with self.assertRaisesRegex(signing.ReleaseSigningError, "pointer SHA-256 differs"):
            signing.verify_release_publication(
                pointer, self.manifest, self.signature, self.trust, self.release_root
            )
        pointer.write_bytes(pointer_raw)
        self.manifest.write_bytes(self.manifest.read_bytes().replace(b"original", b"modified"))
        with self.assertRaisesRegex(signing.ReleaseSigningError, "manifest SHA-256 differs"):
            signing.verify_release_publication(
                pointer, self.manifest, self.signature, self.trust, self.release_root
            )

    def test_external_trust_must_also_have_a_protected_directory(self):
        self._sign()
        unprotected = self.root / "unprotected-trust.json"
        self._write_trust(unprotected)
        if os.name == "nt":
            granted = subprocess.run(
                ["icacls.exe", str(unprotected), "/grant", "*S-1-1-0:(W)"],
                capture_output=True, text=True, errors="replace",
            )
            self.assertEqual(granted.returncode, 0, granted.stdout + granted.stderr)
        else:
            unprotected.chmod(0o666)
        with self.assertRaisesRegex(signing.ReleaseSigningError, "directory is not trusted"):
            self._verify(trust=unprotected)

    def test_signature_creation_does_not_overwrite_existing_evidence(self):
        self._sign()
        original = self.signature.read_bytes()
        with self.assertRaises(FileExistsError):
            self._sign()
        self.assertEqual(self.signature.read_bytes(), original)

    def test_manifest_and_signature_must_be_inside_explicit_release_root(self):
        outside_manifest = self.root / "outside-manifest.json"
        outside_manifest.write_bytes(self.manifest.read_bytes())
        signing.sign_release_manifest(
            outside_manifest,
            self.private_keys["local-test-identity"],
            "local-test-identity",
            self.signature,
            openssl=self.openssl,
        )
        with self.assertRaisesRegex(signing.ReleaseSigningError, "inside the release root"):
            signing.verify_release_manifest(
                outside_manifest,
                self.signature,
                self.trust,
                self.release_root,
            )

    def _direct_environment(self) -> dict[str, str]:
        environment = os.environ.copy()
        environment.pop("PYTHONPATH", None)
        environment["PYTHONNOUSERSITE"] = "1"
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        environment["VCB_RELEASE_TRUST_ANCHOR"] = str(self.trust)
        environment["LOCALAPPDATA"] = str(self.root / "direct-local-app-data")
        environment["HOME"] = str(self.root)
        return environment

    def _publish_direct_application(self) -> Path:
        output = self.root / "direct-dist"
        stage = self.root / "direct-stage"
        source = stage / "application-source"
        source.mkdir(parents=True)
        (source / "__main__.py").write_text("print('direct-script-ok')\n", encoding="utf-8")
        zipapp.create_archive(source, stage / "vcb-kem.pyz")
        (stage / "launcher.py").write_bytes(release.LAUNCHER_SOURCE.encode("utf-8"))
        target = release.runtime_target()
        for module in ("_bch_native", "_pke_native"):
            filename = f"{module}{target['ext_suffix']}"
            binary = f"direct-{module}".encode()
            source = f"/* direct {module} test source */\n".encode()
            source_path = stage / "workspace" / "src" / "vcb_kem" / f"{module}.c"
            source_path.parent.mkdir(parents=True, exist_ok=True)
            source_path.write_bytes(source)
            (stage / filename).write_bytes(binary)
            (stage / f"{module}.json").write_text(json.dumps({
                "schema": "vcb-native-build-v1",
                "module": module,
                "target": target,
                "python_sha256": hashlib.sha256(b"direct-python-source").hexdigest(),
                "source": {
                    "path": f"src/vcb_kem/{module}.c",
                    "name": f"{module}.c",
                    "sha256": hashlib.sha256(source).hexdigest(),
                },
                "binary": {"filename": filename, "sha256": hashlib.sha256(binary).hexdigest()},
                "compiler": {"family": "test", "argv": ["test-compiler"]},
            }), encoding="utf-8")
        from scripts import build
        from tests.test_release_evidence import bind_semantic_reports, prepare_workspace

        prepare_workspace(stage)
        context = build._source_snapshot(stage)
        checks = bind_semantic_reports(stage, context)
        manifest = release.make_manifest(stage, checks, False)
        (stage / "release-manifest.json").write_bytes(release.pointer_bytes(manifest))
        with patch.dict(os.environ, {
            "VCB_RELEASE_SIGNING_KEY": str(self.private_keys["local-test-identity"]),
            "VCB_RELEASE_SIGNING_KEY_ID": "local-test-identity",
            "VCB_RELEASE_OPENSSL": self.openssl,
        }):
            release.publish(stage, output, manifest, False)
        return output

    def test_direct_run_release_works_without_pythonpath(self):
        output = self._publish_direct_application()
        script = Path(signing.__file__).resolve().parent / "run_release.py"
        result = subprocess.run(
            [sys.executable, str(script), "--output-root", str(output), "self-test"],
            cwd=self.root,
            env=self._direct_environment(),
            capture_output=True,
            text=True,
            timeout=60,
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), "direct-script-ok")
        self.assertNotIn("ModuleNotFoundError", result.stderr)

    def test_direct_build_reaches_signing_configuration_without_pythonpath(self):
        script = Path(signing.__file__).resolve().parent / "build.py"
        environment = self._direct_environment()
        environment.update({
            "VCB_RELEASE_SIGNING_KEY": str(self.private_keys["local-test-identity"]),
            "VCB_RELEASE_SIGNING_KEY_ID": "not-a-configured-key",
            "VCB_RELEASE_OPENSSL": self.openssl,
        })
        result = subprocess.run(
            [
                sys.executable,
                str(script),
                "--output-root",
                str(self.root / "direct-build-dist"),
            ],
            cwd=self.root,
            env=environment,
            capture_output=True,
            text=True,
            timeout=60,
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("release signing key ID is not trusted", result.stderr)
        self.assertNotIn("ModuleNotFoundError", result.stderr)
        self.assertNotIn("No module named", result.stderr)


if __name__ == "__main__":
    unittest.main()
