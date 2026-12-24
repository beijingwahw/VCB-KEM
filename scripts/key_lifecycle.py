from __future__ import annotations

import argparse
import base64
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import platform
import re
import shutil
import subprocess
import sys
import tempfile

try:
    from . import release_signing as signing
except ImportError:
    import release_signing as signing


class KeyLifecycleError(RuntimeError):
    pass


def _trusted_directory_module():
    try:
        from vcb_kem import _trusted_directory as trusted
        return trusted
    except ImportError:
        pass
    try:
        import _trusted_directory as trusted
        return trusted
    except ImportError:
        pass
    module_path = (
        Path(__file__).resolve().parent.parent
        / "src"
        / "vcb_kem"
        / "_trusted_directory.py"
    )
    specification = importlib.util.spec_from_file_location(
        "_vcb_key_lifecycle_trusted_directory", module_path
    )
    if specification is None or specification.loader is None:
        raise KeyLifecycleError("the trusted-directory module cannot be loaded")
    module = importlib.util.module_from_spec(specification)
    specification.loader.exec_module(module)
    return module


def _json_value(value):
    if isinstance(value, Path):
        return str(value)
    if isinstance(value, bytes):
        return {"bytes": len(value), "sha256": hashlib.sha256(value).hexdigest()}
    if isinstance(value, dict):
        return {str(key): _json_value(item) for key, item in value.items()}
    if isinstance(value, (list, tuple)):
        return [_json_value(item) for item in value]
    return value


def _atomic_replace(path: Path, content: bytes) -> None:
    descriptor, temporary_name = tempfile.mkstemp(
        dir=path.parent, prefix=f".{path.name}-", suffix=".tmp"
    )
    temporary = Path(temporary_name)
    try:
        with os.fdopen(descriptor, "wb") as stream:
            stream.write(content)
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, path)
    finally:
        temporary.unlink(missing_ok=True)


def activate_trust_anchor(
    candidate_path: str | os.PathLike[str],
    live_path: str | os.PathLike[str],
    release_root: str | os.PathLike[str],
) -> dict[str, object]:
    root = Path(release_root).resolve(strict=True)
    if not root.is_dir():
        raise KeyLifecycleError("release root is not a directory")
    candidate = Path(candidate_path).resolve(strict=True)
    live = Path(live_path).resolve()
    for description, path in (("candidate", candidate), ("live", live)):
        if path.is_relative_to(root):
            raise KeyLifecycleError(f"{description} trust anchor must be outside the release root")
    if not candidate.is_file() or not live.parent.is_dir():
        raise KeyLifecycleError("trust candidate or live trust parent is missing")
    trusted = _trusted_directory_module()
    trusted.verify_trusted_file(candidate)
    trusted.verify_trusted_directory(live.parent)
    candidate_policy = signing.load_trust_policy(candidate, release_root=root)
    if candidate_policy["schema"] != signing.LIFECYCLE_TRUST_SCHEMA:
        raise KeyLifecycleError("lifecycle activation requires a v2 trust configuration")
    candidate_raw = candidate.read_bytes()
    candidate_hash = hashlib.sha256(candidate_raw).hexdigest()
    previous_hash = None
    previous_generation = None
    if live.exists():
        trusted.verify_trusted_file(live)
        live_policy = signing.load_trust_policy(live, release_root=root)
        previous_generation = live_policy["generation"]
        previous_raw = live.read_bytes()
        previous_hash = hashlib.sha256(previous_raw).hexdigest()
        if previous_generation is not None:
            candidate_generation = candidate_policy["generation"]
            if candidate_generation < previous_generation:
                raise KeyLifecycleError("stale trust configuration activation is forbidden")
            if candidate_generation == previous_generation:
                if candidate_raw != previous_raw:
                    raise KeyLifecycleError(
                        "a trust generation cannot be replaced with different content"
                    )
                return {
                    "status": "unchanged",
                    "generation": candidate_generation,
                    "trust_sha256": candidate_hash,
                }
        if candidate == live:
            return {
                "status": "unchanged",
                "generation": candidate_policy["generation"],
                "trust_sha256": candidate_hash,
            }
    _atomic_replace(live, candidate_raw)
    try:
        verified = signing.load_trust_policy(live, release_root=root)
        if live.read_bytes() != candidate_raw or verified != candidate_policy:
            raise KeyLifecycleError("activated trust configuration differs from the candidate")
    except BaseException as error:
        if previous_hash is None:
            live.unlink(missing_ok=True)
        else:
            _atomic_replace(live, previous_raw)
        error.add_note("the previous live trust configuration was restored")
        raise
    return {
        "status": "activated",
        "previous_generation": previous_generation,
        "generation": candidate_policy["generation"],
        "previous_trust_sha256": previous_hash,
        "trust_sha256": candidate_hash,
        "active_key_ids": sorted(candidate_policy["active_keys"]),
        "revoked_key_ids": sorted(
            name
            for name, entry in candidate_policy["keys"].items()
            if entry["status"] == "revoked"
        ),
    }


def _publication_files(pointer: Path, root: Path, pointer_raw: bytes):
    document = signing.decode_json(pointer_raw, "release pointer")
    if not isinstance(document, dict) or not isinstance(document.get("manifest"), str):
        raise KeyLifecycleError("release pointer does not name a manifest")
    value = document["manifest"]
    if "\\" in value or "\0" in value:
        raise KeyLifecycleError("unsafe release manifest path")
    relative = PurePosixPath(value)
    if relative.is_absolute() or ".." in relative.parts or not relative.parts:
        raise KeyLifecycleError("unsafe release manifest path")
    manifest = root.joinpath(*relative.parts).resolve(strict=True)
    if not manifest.is_relative_to(root) or not manifest.is_file():
        raise KeyLifecycleError("release manifest escapes the release root")
    return manifest, manifest.parent / "release-manifest.sig.json"


def _verify_pointer(
    pointer: Path,
    trust_anchor: Path,
    root: Path,
    pointer_raw: bytes | None = None,
):
    raw = pointer.read_bytes() if pointer_raw is None else pointer_raw
    manifest, signature = _publication_files(pointer, root, raw)
    return signing.verify_release_publication(
        pointer,
        manifest,
        signature,
        trust_anchor,
        root,
        pointer_bytes=raw,
    )


def rollback_signed_pointer(
    current_pointer_path: str | os.PathLike[str],
    target_pointer_path: str | os.PathLike[str],
    trust_anchor_path: str | os.PathLike[str],
    release_root: str | os.PathLike[str],
    *,
    expected_target_manifest_sha256: str,
) -> dict[str, object]:
    root = Path(release_root).resolve(strict=True)
    current = Path(current_pointer_path).resolve(strict=True)
    target = Path(target_pointer_path).resolve(strict=True)
    trust_anchor = Path(trust_anchor_path).resolve(strict=True)
    if not current.is_relative_to(root) or not target.is_relative_to(root):
        raise KeyLifecycleError("release pointers must be inside the release root")
    if re.fullmatch(r"[0-9a-f]{64}", expected_target_manifest_sha256) is None:
        raise KeyLifecycleError("an exact target manifest SHA-256 is required")
    current_raw = current.read_bytes()
    target_raw = target.read_bytes()
    _verify_pointer(current, trust_anchor, root, current_raw)
    authenticated = _verify_pointer(target, trust_anchor, root, target_raw)
    actual_target = authenticated["payload"]["manifest_sha256"]
    if actual_target != expected_target_manifest_sha256:
        raise KeyLifecycleError("rollback target does not match the approved manifest SHA-256")
    if current_raw == target_raw:
        return {
            "status": "unchanged",
            "manifest_sha256": actual_target,
            "pointer_sha256": hashlib.sha256(current_raw).hexdigest(),
        }
    previous_hash = hashlib.sha256(current_raw).hexdigest()
    _atomic_replace(current, target_raw)
    try:
        _verify_pointer(current, trust_anchor, root, target_raw)
        if current.read_bytes() != target_raw:
            raise KeyLifecycleError("rollback pointer differs from the authenticated target")
    except BaseException as error:
        _atomic_replace(current, current_raw)
        error.add_note("the previous current pointer was restored")
        raise
    return {
        "status": "rolled-back",
        "previous_pointer_sha256": previous_hash,
        "pointer_sha256": hashlib.sha256(target_raw).hexdigest(),
        "manifest_sha256": actual_target,
    }


def _run_openssl(arguments: list[str], *, input_bytes: bytes | None = None) -> bytes:
    completed = subprocess.run(
        arguments,
        input=input_bytes,
        capture_output=True,
        check=False,
        timeout=60,
    )
    if completed.returncode:
        detail = completed.stderr.decode("utf-8", errors="replace").strip()
        raise KeyLifecycleError(f"OpenSSL command failed: {detail}")
    return completed.stdout


def run_local_acceptance(
    output_root: str | os.PathLike[str], *, openssl: str = "openssl"
) -> dict[str, object]:
    root = Path(output_root).resolve()
    if root.exists() and any(root.iterdir()):
        raise KeyLifecycleError("local acceptance requires a new or empty output directory")
    root.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="vcb-key-lifecycle-"))
    release_root = work / "dist"
    checks = []
    started = datetime.now(timezone.utc).isoformat()

    def record(name: str, operation):
        try:
            detail = operation()
        except BaseException as error:
            checks.append({
                "name": name,
                "passed": False,
                "error": f"{type(error).__name__}: {error}",
            })
            raise
        checks.append({"name": name, "passed": True, "detail": _json_value(detail)})
        return detail

    def expect_failure(name: str, message: str, operation):
        def check():
            try:
                operation()
            except (signing.ReleaseSigningError, KeyLifecycleError) as error:
                if message not in str(error):
                    raise KeyLifecycleError(
                        f"expected error containing {message!r}, got {error}"
                    ) from error
                return {"expected_error": str(error)}
            raise KeyLifecycleError(f"{name} unexpectedly succeeded")
        return record(name, check)

    identities = {}
    try:
        release_root.mkdir(parents=True)
        trusted = _trusted_directory_module()
        protected = trusted.create_trusted_directory(work / "protected")
        key_directory = trusted.create_trusted_directory(protected / "private-keys")
        candidate_directory = trusted.create_trusted_directory(protected / "candidates")
        live_directory = trusted.create_trusted_directory(protected / "live")
        live_trust = live_directory / "release-keys.json"
        openssl_version = _run_openssl([openssl, "version"]).decode().strip()
        for key_id in ("lifecycle-a", "lifecycle-b"):
            private_key = key_directory / f"{key_id}.pem"
            _run_openssl([
                openssl,
                "genpkey",
                "-algorithm",
                "RSA",
                "-pkeyopt",
                "rsa_keygen_bits:2048",
                "-out",
                str(private_key),
            ])
            public_der = _run_openssl([
                openssl,
                "pkey",
                "-in",
                str(private_key),
                "-pubout",
                "-outform",
                "DER",
            ])
            identities[key_id] = {
                "private_key": private_key,
                "public_der": public_der,
                "spki_sha256": hashlib.sha256(public_der).hexdigest(),
            }

        def custody():
            for identity in identities.values():
                trusted.verify_trusted_file(identity["private_key"])
                if identity["private_key"].is_relative_to(release_root):
                    raise KeyLifecycleError("private key is inside the release root")
            if any(release_root.glob("*.pem")):
                raise KeyLifecycleError("private key material leaked into the release root")
            return {
                "storage": "protected-local-files-for-technical-test-only",
                "private_keys_outside_release_root": True,
                "production_hsm_or_kms": False,
            }

        record("custody-local-access-control", custody)
        live_policy = None

        def write_candidate(name: str, generation: int, statuses: dict[str, str]) -> Path:
            document = {
                "schema": signing.LIFECYCLE_TRUST_SCHEMA,
                "generation": generation,
                "keys": {
                    key_id: {
                        "algorithm": signing.ALGORITHM,
                        "public_key_spki_der_base64": base64.b64encode(
                            identities[key_id]["public_der"]
                        ).decode("ascii"),
                        "status": statuses[key_id],
                    }
                    for key_id in sorted(statuses)
                },
            }
            path = candidate_directory / f"{name}.json"
            path.write_bytes(signing.canonical_json(document))
            return path

        def activate(name: str, candidate: Path):
            nonlocal live_policy
            result = activate_trust_anchor(candidate, live_trust, release_root)
            live_policy = signing.load_trust_policy(live_trust, release_root=release_root)
            return result

        generation_1 = write_candidate("generation-1", 1, {"lifecycle-a": "active"})
        record("initial-trust-activation", lambda: activate("initial", generation_1))

        def publish(name: str, key_id: str):
            directory = release_root / name
            directory.mkdir()
            manifest = directory / "release-manifest.json"
            manifest_raw = signing.canonical_json({
                "schema": "vcb-key-lifecycle-test-manifest-v1",
                "name": name,
            })
            manifest.write_bytes(manifest_raw)
            pointer = directory / "pointer.json"
            pointer_raw = signing.canonical_json({
                "schema": "vcb-release-pointer-v1",
                "target_id": "local-key-lifecycle",
                "manifest": f"{name}/release-manifest.json",
                "manifest_sha256": hashlib.sha256(manifest_raw).hexdigest(),
                "launcher_sha256": "0" * 64,
            })
            pointer.write_bytes(pointer_raw)
            signing.sign_release_publication(
                manifest,
                pointer_raw,
                identities[key_id]["private_key"],
                key_id,
                directory / "release-manifest.sig.json",
                openssl=openssl,
            )
            authenticated = _verify_pointer(pointer, live_trust, release_root)
            return {
                "pointer": pointer,
                "pointer_raw": pointer_raw,
                "manifest_sha256": authenticated["payload"]["manifest_sha256"],
                "key_id": key_id,
            }

        old_a = record("sign-with-initial-key", lambda: publish("old-a", "lifecycle-a"))
        generation_2 = write_candidate("generation-2", 2, {
            "lifecycle-a": "active",
            "lifecycle-b": "active",
        })
        record("overlapping-key-rotation", lambda: activate("rotation", generation_2))
        record(
            "old-key-remains-valid-during-overlap",
            lambda: _verify_pointer(old_a["pointer"], live_trust, release_root)["payload"],
        )
        rollback_target = record(
            "sign-with-rotated-key", lambda: publish("rollback-target", "lifecycle-b")
        )
        generation_3 = write_candidate("generation-3", 3, {
            "lifecycle-a": "revoked",
            "lifecycle-b": "active",
        })
        record("revoke-old-key", lambda: activate("revocation", generation_3))
        expect_failure(
            "revoked-key-cannot-authenticate",
            "revoked",
            lambda: _verify_pointer(old_a["pointer"], live_trust, release_root),
        )
        current = record(
            "rotated-key-remains-valid",
            lambda: publish("current-release", "lifecycle-b"),
        )
        current_pointer = release_root / "current.json"
        _atomic_replace(current_pointer, current["pointer_raw"])
        record(
            "authenticated-release-pointer-rollback",
            lambda: rollback_signed_pointer(
                current_pointer,
                rollback_target["pointer"],
                live_trust,
                release_root,
                expected_target_manifest_sha256=rollback_target["manifest_sha256"],
            ),
        )
        if current_pointer.read_bytes() != rollback_target["pointer_raw"]:
            raise KeyLifecycleError("rollback did not select the authenticated target")
        before_rejected_rollback = current_pointer.read_bytes()
        expect_failure(
            "revoked-key-rollback-is-rejected",
            "revoked",
            lambda: rollback_signed_pointer(
                current_pointer,
                old_a["pointer"],
                live_trust,
                release_root,
                expected_target_manifest_sha256=old_a["manifest_sha256"],
            ),
        )
        if current_pointer.read_bytes() != before_rejected_rollback:
            raise KeyLifecycleError("rejected rollback changed the current pointer")
        tampered = release_root / "tampered-pointer.json"
        tampered.write_bytes(current["pointer_raw"].replace(
            b'"launcher_sha256":"0', b'"launcher_sha256":"1', 1
        ))
        expect_failure(
            "tampered-rollback-target-is-rejected",
            "pointer SHA-256 differs",
            lambda: rollback_signed_pointer(
                current_pointer,
                tampered,
                live_trust,
                release_root,
                expected_target_manifest_sha256=current["manifest_sha256"],
            ),
        )
        if current_pointer.read_bytes() != before_rejected_rollback:
            raise KeyLifecycleError("tampered rollback changed the current pointer")
        live_before_stale = live_trust.read_bytes()
        expect_failure(
            "stale-trust-rollback-is-rejected",
            "stale",
            lambda: activate_trust_anchor(generation_2, live_trust, release_root),
        )
        if live_trust.read_bytes() != live_before_stale:
            raise KeyLifecycleError("stale activation changed the live trust anchor")
        reactivation = write_candidate("generation-3-reactivation", 3, {
            "lifecycle-a": "active",
            "lifecycle-b": "active",
        })
        expect_failure(
            "same-generation-key-reactivation-is-rejected",
            "different content",
            lambda: activate_trust_anchor(reactivation, live_trust, release_root),
        )
        if live_trust.read_bytes() != live_before_stale:
            raise KeyLifecycleError("same-generation activation changed the live trust anchor")
        passed = all(check["passed"] for check in checks)
        report = {
            "schema": "vcb-key-lifecycle-local-acceptance-v1",
            "scope": "local-technical-acceptance-only",
            "passed": passed,
            "started_utc": started,
            "completed_utc": datetime.now(timezone.utc).isoformat(),
            "openssl": openssl_version,
            "platform": {
                "python": platform.python_version(),
                "system": platform.system(),
                "machine": platform.machine(),
            },
            "source_sha256": {
                "scripts/key_lifecycle.py": hashlib.sha256(
                    Path(__file__).read_bytes()
                ).hexdigest(),
                "scripts/release_signing.py": hashlib.sha256(
                    Path(signing.__file__).read_bytes()
                ).hexdigest(),
                "src/vcb_kem/_trusted_directory.py": hashlib.sha256(
                    Path(trusted.__file__).read_bytes()
                ).hexdigest(),
            },
            "final_trust": {
                "generation": live_policy["generation"],
                "active_key_ids": sorted(live_policy["active_keys"]),
                "revoked_key_ids": sorted(
                    name
                    for name, entry in live_policy["keys"].items()
                    if entry["status"] == "revoked"
                ),
            },
            "checks": checks,
            "private_key_material_retained": False,
            "production_acceptance": {
                "status": "blocked",
                "accepted": False,
                "blockers": [
                    "No production HSM/KMS, dual-control, backup or destruction evidence was supplied.",
                    "No independently approved trust-anchor distribution or production deployment evidence was supplied.",
                    "KEM decapsulation-key persistence, rotation, revocation and recovery are not implemented.",
                    "The research implementation has not passed independent production security review.",
                ],
            },
        }
    except BaseException as error:
        report = {
            "schema": "vcb-key-lifecycle-local-acceptance-v1",
            "scope": "local-technical-acceptance-only",
            "passed": False,
            "started_utc": started,
            "completed_utc": datetime.now(timezone.utc).isoformat(),
            "checks": checks,
            "error": {"type": type(error).__name__, "message": str(error)},
            "private_key_material_retained": False,
            "production_acceptance": {"status": "blocked", "accepted": False},
        }
        raise
    finally:
        shutil.rmtree(work, ignore_errors=True)
        report_bytes = json.dumps(
            report, indent=2, ensure_ascii=False, allow_nan=False
        ).encode("utf-8") + b"\n"
        _atomic_replace(root / "key-lifecycle-acceptance.json", report_bytes)
    return report


def _inspect(path: Path, release_root: Path) -> dict[str, object]:
    policy = signing.load_trust_policy(path, release_root=release_root)
    return {
        "schema": policy["schema"],
        "generation": policy["generation"],
        "keys": {
            name: {
                "status": entry["status"],
                "spki_sha256": entry["spki_sha256"],
            }
            for name, entry in sorted(policy["keys"].items())
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Activate lifecycle trust policy or run a local technical acceptance drill"
    )
    subcommands = parser.add_subparsers(dest="command", required=True)
    inspect_parser = subcommands.add_parser("inspect")
    inspect_parser.add_argument("--trust-anchor", type=Path, required=True)
    inspect_parser.add_argument("--release-root", type=Path, required=True)
    for name in ("activate",):
        command = subcommands.add_parser(name)
        command.add_argument("--candidate", type=Path, required=True)
        command.add_argument("--live", type=Path, required=True)
        command.add_argument("--release-root", type=Path, required=True)
    rollback = subcommands.add_parser("rollback-pointer")
    rollback.add_argument("--current", type=Path, required=True)
    rollback.add_argument("--target", type=Path, required=True)
    rollback.add_argument("--trust-anchor", type=Path, required=True)
    rollback.add_argument("--release-root", type=Path, required=True)
    rollback.add_argument("--expected-manifest-sha256", required=True)
    acceptance = subcommands.add_parser("local-acceptance")
    acceptance.add_argument("--output-root", type=Path, required=True)
    acceptance.add_argument("--openssl", default=os.environ.get("VCB_RELEASE_OPENSSL", "openssl"))
    arguments = parser.parse_args()
    try:
        if arguments.command == "inspect":
            result = _inspect(arguments.trust_anchor, arguments.release_root)
        elif arguments.command == "activate":
            result = activate_trust_anchor(
                arguments.candidate, arguments.live, arguments.release_root
            )
        elif arguments.command == "rollback-pointer":
            result = rollback_signed_pointer(
                arguments.current,
                arguments.target,
                arguments.trust_anchor,
                arguments.release_root,
                expected_target_manifest_sha256=arguments.expected_manifest_sha256,
            )
        else:
            result = run_local_acceptance(
                arguments.output_root, openssl=arguments.openssl
            )
    except (OSError, RuntimeError) as error:
        parser.exit(1, f"key lifecycle operation failed: {error}\n")
    print(json.dumps(result, indent=2, ensure_ascii=False, allow_nan=False))


if __name__ == "__main__":
    main()
