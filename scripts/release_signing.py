"""Authenticated release manifest and pointer bytes with an external trust anchor.

The only signature algorithm is RSA-PKCS1V15-SHA256 (RSASSA-PKCS1-v1_5 with
SHA-256 and the standard DER DigestInfo). OpenSSL is used only to create raw
signatures; verification, strict DER parsing, and RSA verification use the
Python standard library. Signature envelopes, signed payloads, and trust
configuration files are exact canonical JSON bytes: UTF-8, sorted keys, no
insignificant whitespace, no NaN/infinity, no duplicate keys, and no trailing
newline. Manifests and pointers need not be canonical because their exact bytes
and lengths are signed.

The trust configuration is a protected regular file outside the explicit
release root, below a protected directory. It contains trusted SPKI public keys
directly; public keys or trust files inside the release are never fallback
trust anchors. Lifecycle v2 configurations additionally bind a generation and
an active/revoked state to each key; only active keys can authenticate.
Publication verification returns the exact authenticated bytes so callers
never need to parse a second, unauthenticated read.
"""

from __future__ import annotations

import base64
import binascii
import hashlib
import hmac
import json
import os
from pathlib import Path
import re
import subprocess
from typing import Any

SIGNATURE_SCHEMA = "vcb-release-signature-v1"
PAYLOAD_SCHEMA = "vcb-release-signing-payload-v1"
PUBLICATION_PAYLOAD_SCHEMA = "vcb-release-signing-payload-v2"
TRUST_SCHEMA = "vcb-release-trust-v1"
LIFECYCLE_TRUST_SCHEMA = "vcb-release-trust-v2"
ALGORITHM = "RSA-PKCS1V15-SHA256"

_SIGNATURE_LIMIT = 65536
_PAYLOAD_LIMIT = 16384
_TRUST_LIMIT = 1048576
_MAX_RSA_SIGNATURE_BYTES = 4096
_KEY_ID = re.compile(r"[A-Za-z0-9._-]{1,128}")
_SHA256 = re.compile(r"[0-9a-f]{64}")
_RSA_ENCRYPTION_OID = bytes.fromhex("2a864886f70d010101")
_SHA256_DIGEST_INFO_PREFIX = bytes.fromhex("3031300d060960864801650304020105000420")


class ReleaseSigningError(RuntimeError):
    pass


def canonical_json(document: Any) -> bytes:
    try:
        return json.dumps(
            document,
            ensure_ascii=False,
            allow_nan=False,
            sort_keys=True,
            separators=(",", ":"),
        ).encode("utf-8")
    except (TypeError, ValueError, UnicodeError) as error:
        raise ReleaseSigningError("document cannot be encoded as canonical JSON") from error


def _reject_constant(value: str) -> None:
    raise ReleaseSigningError(f"non-finite JSON number is forbidden: {value}")


def _unique_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ReleaseSigningError(f"duplicate JSON object key: {key}")
        result[key] = value
    return result


def _decode_json(raw: bytes, description: str) -> Any:
    try:
        return json.loads(
            raw.decode("utf-8"),
            object_pairs_hook=_unique_object,
            parse_constant=_reject_constant,
        )
    except ReleaseSigningError:
        raise
    except (UnicodeError, ValueError, RecursionError) as error:
        raise ReleaseSigningError(f"invalid {description} JSON") from error


def _decode_canonical_json(raw: bytes, description: str) -> Any:
    document = _decode_json(raw, description)
    if canonical_json(document) != raw:
        raise ReleaseSigningError(f"{description} is not exact canonical JSON")
    return document


def _read_limited(path: Path, limit: int, description: str) -> bytes:
    with path.open("rb") as stream:
        raw = stream.read(limit + 1)
    if len(raw) > limit:
        raise ReleaseSigningError(f"{description} exceeds the size limit")
    return raw


def _decode_base64(value: Any, description: str) -> bytes:
    if not isinstance(value, str) or not value:
        raise ReleaseSigningError(f"{description} must be nonempty base64")
    try:
        raw = base64.b64decode(value.encode("ascii"), validate=True)
    except (UnicodeError, binascii.Error, ValueError) as error:
        raise ReleaseSigningError(f"invalid {description} base64") from error
    if base64.b64encode(raw).decode("ascii") != value:
        raise ReleaseSigningError(f"noncanonical {description} base64")
    return raw


def _key_id(value: Any) -> str:
    if not isinstance(value, str) or _KEY_ID.fullmatch(value) is None:
        raise ReleaseSigningError("invalid release signing key ID")
    return value


class _DerReader:
    def __init__(self, raw: bytes):
        self.raw = raw
        self.offset = 0

    def read(self, expected_tag: int) -> bytes:
        if self.offset >= len(self.raw):
            raise ReleaseSigningError("truncated RSA public key DER")
        tag = self.raw[self.offset]
        self.offset += 1
        if self.offset >= len(self.raw):
            raise ReleaseSigningError("truncated RSA public key DER length")
        first = self.raw[self.offset]
        self.offset += 1
        if first < 128:
            length = first
        else:
            count = first & 0x7F
            if count == 0 or count > 4 or self.offset + count > len(self.raw):
                raise ReleaseSigningError("invalid RSA public key DER length")
            length_bytes = self.raw[self.offset:self.offset + count]
            self.offset += count
            if length_bytes[0] == 0:
                raise ReleaseSigningError("nonminimal RSA public key DER length")
            length = int.from_bytes(length_bytes, "big")
            if length < 128:
                raise ReleaseSigningError("nonminimal RSA public key DER length")
        end = self.offset + length
        if end > len(self.raw):
            raise ReleaseSigningError("truncated RSA public key DER value")
        value = self.raw[self.offset:end]
        self.offset = end
        if tag != expected_tag:
            raise ReleaseSigningError("unexpected RSA public key DER tag")
        return value

    def finish(self) -> None:
        if self.offset != len(self.raw):
            raise ReleaseSigningError("trailing RSA public key DER data")


def _der_integer(reader: _DerReader) -> int:
    raw = reader.read(0x02)
    if not raw or raw[0] & 0x80:
        raise ReleaseSigningError("RSA public key integers must be positive")
    if len(raw) > 1 and raw[0] == 0 and not raw[1] & 0x80:
        raise ReleaseSigningError("nonminimal RSA public key integer")
    return int.from_bytes(raw, "big")


def _rsa_public_key(spki_der: bytes) -> tuple[int, int]:
    outer = _DerReader(spki_der)
    spki = _DerReader(outer.read(0x30))
    outer.finish()
    algorithm = _DerReader(spki.read(0x30))
    if algorithm.read(0x06) != _RSA_ENCRYPTION_OID:
        raise ReleaseSigningError("trusted key is not an RSA encryption key")
    if algorithm.read(0x05) != b"":
        raise ReleaseSigningError("invalid RSA algorithm parameters")
    algorithm.finish()
    bit_string = spki.read(0x03)
    spki.finish()
    if len(bit_string) < 2 or bit_string[0] != 0:
        raise ReleaseSigningError("invalid RSA public key BIT STRING")
    encoded_key = _DerReader(bit_string[1:])
    key = _DerReader(encoded_key.read(0x30))
    encoded_key.finish()
    modulus = _der_integer(key)
    exponent = _der_integer(key)
    key.finish()
    if not 2048 <= modulus.bit_length() <= 16384 or modulus % 2 == 0:
        raise ReleaseSigningError("RSA modulus size is outside the supported range")
    if exponent < 3 or exponent % 2 == 0 or exponent.bit_length() > 64:
        raise ReleaseSigningError("unsupported RSA public exponent")
    return modulus, exponent


def _verify_rsa_signature(
    public_key: tuple[int, int], payload: bytes, signature: bytes
) -> None:
    modulus, exponent = public_key
    size = (modulus.bit_length() + 7) // 8
    if len(signature) != size:
        raise ReleaseSigningError("RSA signature length does not match the trusted key")
    encoded_integer = int.from_bytes(signature, "big")
    if encoded_integer >= modulus:
        raise ReleaseSigningError(
            "RSA release signature verification failed: representative is out of range"
        )
    digest_info = _SHA256_DIGEST_INFO_PREFIX + hashlib.sha256(payload).digest()
    if size < len(digest_info) + 11:
        raise ReleaseSigningError("RSA modulus is too small for SHA-256 signatures")
    expected = (
        b"\x00\x01"
        + b"\xff" * (size - len(digest_info) - 3)
        + b"\x00"
        + digest_info
    )
    actual = pow(encoded_integer, exponent, modulus).to_bytes(size, "big")
    if not hmac.compare_digest(actual, expected):
        raise ReleaseSigningError("RSA release signature verification failed")


def _release_root(path: str | os.PathLike[str]) -> Path:
    root = Path(path).resolve(strict=True)
    if not root.is_dir():
        raise ReleaseSigningError("release root is not a directory")
    return root


def _release_file(
    path: str | os.PathLike[str], root: Path, description: str
) -> Path:
    result = Path(path).resolve(strict=True)
    if not result.is_relative_to(root) or not result.is_file():
        raise ReleaseSigningError(f"{description} must be a file inside the release root")
    return result


def _trust_file(
    path: str | os.PathLike[str], root: Path
) -> Path:
    result = Path(path).resolve(strict=True)
    if result.is_relative_to(root):
        raise ReleaseSigningError("release trust anchor must be outside the release root")
    if not result.is_file():
        raise ReleaseSigningError("release trust anchor is not a file")
    return result


def decode_trust_policy(raw: bytes) -> dict[str, Any]:
    document = _decode_canonical_json(raw, "release trust configuration")
    if not isinstance(document, dict) or "schema" not in document:
        raise ReleaseSigningError("invalid release trust configuration fields")
    schema = document["schema"]
    if schema == TRUST_SCHEMA:
        if set(document) != {"schema", "keys"}:
            raise ReleaseSigningError("invalid release trust configuration fields")
        generation = None
        required_entry_fields = {"algorithm", "public_key_spki_der_base64"}
    elif schema == LIFECYCLE_TRUST_SCHEMA:
        if set(document) != {"schema", "generation", "keys"}:
            raise ReleaseSigningError("invalid release trust configuration fields")
        generation = document["generation"]
        if type(generation) is not int or not 1 <= generation <= 0x7FFFFFFFFFFFFFFF:
            raise ReleaseSigningError("invalid release trust generation")
        required_entry_fields = {
            "algorithm",
            "public_key_spki_der_base64",
            "status",
        }
    else:
        raise ReleaseSigningError("unsupported release trust configuration schema")
    configured = document["keys"]
    if not isinstance(configured, dict) or not configured:
        raise ReleaseSigningError("release trust configuration must contain keys")
    keys = {}
    active_keys = {}
    fingerprints = {}
    for name, entry in configured.items():
        key_id = _key_id(name)
        if not isinstance(entry, dict) or set(entry) != required_entry_fields:
            raise ReleaseSigningError(f"invalid trusted key entry: {key_id}")
        if entry["algorithm"] != ALGORITHM:
            raise ReleaseSigningError(f"unsupported trusted key algorithm: {key_id}")
        status = "active" if generation is None else entry["status"]
        if status not in {"active", "revoked"}:
            raise ReleaseSigningError(f"invalid trusted key status: {key_id}")
        der = _decode_base64(
            entry["public_key_spki_der_base64"],
            f"trusted public key {key_id}",
        )
        public_key = _rsa_public_key(der)
        fingerprint = hashlib.sha256(der).hexdigest()
        if generation is not None and fingerprint in fingerprints.values():
            raise ReleaseSigningError(f"duplicate trusted public key: {key_id}")
        fingerprints[key_id] = fingerprint
        keys[key_id] = {
            "status": status,
            "public_key": public_key,
            "spki_sha256": fingerprint,
        }
        if status == "active":
            active_keys[key_id] = public_key
    if not active_keys:
        raise ReleaseSigningError("release trust configuration must contain an active key")
    return {
        "schema": schema,
        "generation": generation,
        "keys": keys,
        "active_keys": active_keys,
    }


def _parse_trust(raw: bytes) -> dict[str, tuple[int, int]]:
    return decode_trust_policy(raw)["active_keys"]


def decode_json(raw: bytes, description: str) -> Any:
    return _decode_json(raw, description)


def _trusted_file_verifier():
    try:
        from _trusted_directory import verify_trusted_file
        return verify_trusted_file
    except ImportError:
        pass
    try:
        from vcb_kem._trusted_directory import verify_trusted_file
        return verify_trusted_file
    except ImportError:
        pass

    import importlib.util

    module_path = (
        Path(__file__).resolve().parent.parent / "src" / "vcb_kem" / "_trusted_directory.py"
    )
    if not module_path.is_file():
        raise ReleaseSigningError("the project trusted-directory module is missing")
    specification = importlib.util.spec_from_file_location(
        "_vcb_release_trusted_directory", module_path
    )
    if specification is None or specification.loader is None:
        raise ReleaseSigningError("the project trusted-directory module cannot be loaded")
    module = importlib.util.module_from_spec(specification)
    specification.loader.exec_module(module)
    return module.verify_trusted_file


def load_trust_policy(
    path: str | os.PathLike[str], *, release_root: str | os.PathLike[str]
) -> dict[str, Any]:
    root = _release_root(release_root)
    trust_path = _trust_file(path, root)
    verify_trusted_file = _trusted_file_verifier()
    try:
        verify_trusted_file(trust_path)
    except RuntimeError as error:
        raise ReleaseSigningError("release trust anchor file or directory is not trusted") from error
    return decode_trust_policy(
        _read_limited(trust_path, _TRUST_LIMIT, "release trust configuration")
    )


def load_trust_anchor(
    path: str | os.PathLike[str], *, release_root: str | os.PathLike[str]
) -> dict[str, tuple[int, int]]:
    """Load active trusted RSA keys from a protected directory outside release_root."""
    return load_trust_policy(path, release_root=release_root)["active_keys"]


def _openssl_sign(openssl: str, private_key: Path, payload: bytes) -> bytes:
    try:
        completed = subprocess.run(
            [openssl, "dgst", "-sha256", "-sign", str(private_key)],
            input=payload,
            capture_output=True,
            check=False,
            timeout=60,
        )
    except (OSError, subprocess.SubprocessError) as error:
        raise ReleaseSigningError("OpenSSL release signing could not be executed") from error
    if completed.returncode != 0:
        detail = completed.stderr.decode("utf-8", errors="replace").strip()
        raise ReleaseSigningError(f"OpenSSL release signing failed: {detail}")
    if not completed.stdout or len(completed.stdout) > _MAX_RSA_SIGNATURE_BYTES:
        raise ReleaseSigningError("OpenSSL returned an invalid release signature size")
    return completed.stdout


def sign_release_manifest(
    manifest_path: str | os.PathLike[str],
    private_key_path: str | os.PathLike[str],
    key_id: str,
    signature_path: str | os.PathLike[str],
    *,
    openssl: str = "openssl",
) -> Path:
    """Sign exact manifest bytes and exclusively create signature_path.

    key_id names the external trust-configuration entry intended to verify this
    local signing identity. This function does not establish a production trust
    anchor or claim that the supplied private key is a production identity.
    """
    manifest = Path(manifest_path).resolve(strict=True)
    private_key = Path(private_key_path).resolve(strict=True)
    if not manifest.is_file() or not private_key.is_file():
        raise ReleaseSigningError("manifest and signing private key must be files")
    identity = _key_id(key_id)
    raw = manifest.read_bytes()
    payload = canonical_json({
        "schema": PAYLOAD_SCHEMA,
        "algorithm": ALGORITHM,
        "key_id": identity,
        "manifest_bytes": len(raw),
        "manifest_sha256": hashlib.sha256(raw).hexdigest(),
    })
    signature = _openssl_sign(openssl, private_key, payload)
    envelope = canonical_json({
        "schema": SIGNATURE_SCHEMA,
        "payload": base64.b64encode(payload).decode("ascii"),
        "signature": base64.b64encode(signature).decode("ascii"),
    })
    destination = Path(signature_path)
    if not destination.parent.is_dir():
        raise ReleaseSigningError("release signature parent directory does not exist")
    created = False
    try:
        with destination.open("xb") as stream:
            created = True
            stream.write(envelope)
            stream.flush()
            os.fsync(stream.fileno())
    except BaseException:
        if created:
            destination.unlink(missing_ok=True)
        raise
    return destination


def verify_release_manifest(
    manifest_path: str | os.PathLike[str],
    signature_path: str | os.PathLike[str],
    trust_anchor_path: str | os.PathLike[str],
    release_root: str | os.PathLike[str],
) -> dict[str, Any]:
    """Authenticate exact manifest bytes or raise; never select a fallback key."""
    root = _release_root(release_root)
    manifest = _release_file(manifest_path, root, "release manifest")
    signature_file = _release_file(signature_path, root, "release signature")
    trust_policy = load_trust_policy(trust_anchor_path, release_root=root)
    trusted_keys = trust_policy["active_keys"]

    envelope = _decode_canonical_json(
        _read_limited(signature_file, _SIGNATURE_LIMIT, "release signature"),
        "release signature envelope",
    )
    if not isinstance(envelope, dict) or set(envelope) != {
        "schema",
        "payload",
        "signature",
    }:
        raise ReleaseSigningError("invalid release signature envelope fields")
    if envelope["schema"] != SIGNATURE_SCHEMA:
        raise ReleaseSigningError("unsupported release signature schema")
    payload_bytes = _decode_base64(envelope["payload"], "signed payload")
    if len(payload_bytes) > _PAYLOAD_LIMIT:
        raise ReleaseSigningError("signed payload exceeds the size limit")
    payload = _decode_canonical_json(payload_bytes, "signed payload")
    if not isinstance(payload, dict) or set(payload) != {
        "schema",
        "algorithm",
        "key_id",
        "manifest_bytes",
        "manifest_sha256",
    }:
        raise ReleaseSigningError("invalid signed payload fields")
    if payload["schema"] != PAYLOAD_SCHEMA:
        raise ReleaseSigningError("unsupported signed payload schema")
    if payload["algorithm"] != ALGORITHM:
        raise ReleaseSigningError("unsupported release signature algorithm")
    identity = _key_id(payload["key_id"])
    if identity not in trusted_keys:
        configured = trust_policy["keys"].get(identity)
        if configured is not None and configured["status"] == "revoked":
            raise ReleaseSigningError(f"release signing key is revoked: {identity}")
        raise ReleaseSigningError(f"release signing key is not trusted: {identity}")
    if type(payload["manifest_bytes"]) is not int or payload["manifest_bytes"] < 0:
        raise ReleaseSigningError("invalid signed manifest length")
    if not isinstance(payload["manifest_sha256"], str) or _SHA256.fullmatch(
        payload["manifest_sha256"]
    ) is None:
        raise ReleaseSigningError("invalid signed manifest SHA-256")
    signature = _decode_base64(envelope["signature"], "RSA release signature")
    _verify_rsa_signature(trusted_keys[identity], payload_bytes, signature)

    raw = manifest.read_bytes()
    if len(raw) != payload["manifest_bytes"]:
        raise ReleaseSigningError("release manifest length differs from signed bytes")
    actual_hash = hashlib.sha256(raw).hexdigest()
    if not hmac.compare_digest(actual_hash, payload["manifest_sha256"]):
        raise ReleaseSigningError("release manifest SHA-256 differs from signed bytes")
    return payload


def sign_release_publication(
    manifest_path: str | os.PathLike[str],
    pointer_bytes: bytes,
    private_key_path: str | os.PathLike[str],
    key_id: str,
    signature_path: str | os.PathLike[str],
    *,
    openssl: str = "openssl",
) -> Path:
    manifest = Path(manifest_path).resolve(strict=True)
    private_key = Path(private_key_path).resolve(strict=True)
    if not manifest.is_file() or not private_key.is_file() or not isinstance(pointer_bytes, bytes):
        raise ReleaseSigningError("manifest, pointer bytes and signing private key are required")
    identity = _key_id(key_id)
    manifest_bytes = manifest.read_bytes()
    payload = canonical_json({
        "schema": PUBLICATION_PAYLOAD_SCHEMA,
        "algorithm": ALGORITHM,
        "key_id": identity,
        "manifest_bytes": len(manifest_bytes),
        "manifest_sha256": hashlib.sha256(manifest_bytes).hexdigest(),
        "pointer_bytes": len(pointer_bytes),
        "pointer_sha256": hashlib.sha256(pointer_bytes).hexdigest(),
    })
    signature = _openssl_sign(openssl, private_key, payload)
    envelope = canonical_json({
        "schema": SIGNATURE_SCHEMA,
        "payload": base64.b64encode(payload).decode("ascii"),
        "signature": base64.b64encode(signature).decode("ascii"),
    })
    destination = Path(signature_path)
    if not destination.parent.is_dir():
        raise ReleaseSigningError("release signature parent directory does not exist")
    try:
        with destination.open("xb") as stream:
            stream.write(envelope)
            stream.flush()
            os.fsync(stream.fileno())
    except FileExistsError:
        if destination.read_bytes() != envelope:
            raise ReleaseSigningError("release signature collision with different content")
    except BaseException:
        destination.unlink(missing_ok=True)
        raise
    return destination


def verify_release_publication(
    pointer_path: str | os.PathLike[str],
    manifest_path: str | os.PathLike[str],
    signature_path: str | os.PathLike[str],
    trust_anchor_path: str | os.PathLike[str],
    release_root: str | os.PathLike[str],
    *,
    pointer_bytes: bytes | None = None,
) -> dict[str, Any]:
    root = _release_root(release_root)
    pointer = _release_file(pointer_path, root, "release pointer")
    manifest = _release_file(manifest_path, root, "release manifest")
    signature_file = _release_file(signature_path, root, "release signature")
    trust_policy = load_trust_policy(trust_anchor_path, release_root=root)
    trusted_keys = trust_policy["active_keys"]
    envelope = _decode_canonical_json(
        _read_limited(signature_file, _SIGNATURE_LIMIT, "release signature"),
        "release signature envelope",
    )
    if not isinstance(envelope, dict) or set(envelope) != {"schema", "payload", "signature"}:
        raise ReleaseSigningError("invalid release signature envelope fields")
    if envelope["schema"] != SIGNATURE_SCHEMA:
        raise ReleaseSigningError("unsupported release signature schema")
    payload_bytes = _decode_base64(envelope["payload"], "signed payload")
    if len(payload_bytes) > _PAYLOAD_LIMIT:
        raise ReleaseSigningError("signed payload exceeds the size limit")
    payload = _decode_canonical_json(payload_bytes, "signed payload")
    fields = {
        "schema", "algorithm", "key_id", "manifest_bytes", "manifest_sha256",
        "pointer_bytes", "pointer_sha256",
    }
    if not isinstance(payload, dict) or set(payload) != fields:
        raise ReleaseSigningError("invalid signed publication payload fields")
    if payload["schema"] != PUBLICATION_PAYLOAD_SCHEMA:
        raise ReleaseSigningError("unsupported signed publication payload schema")
    if payload["algorithm"] != ALGORITHM:
        raise ReleaseSigningError("unsupported release signature algorithm")
    identity = _key_id(payload["key_id"])
    if identity not in trusted_keys:
        configured = trust_policy["keys"].get(identity)
        if configured is not None and configured["status"] == "revoked":
            raise ReleaseSigningError(f"release signing key is revoked: {identity}")
        raise ReleaseSigningError(f"release signing key is not trusted: {identity}")
    for name in ("manifest_bytes", "pointer_bytes"):
        if type(payload[name]) is not int or payload[name] < 0:
            raise ReleaseSigningError(f"invalid signed {name.replace('_', ' ')}")
    for name in ("manifest_sha256", "pointer_sha256"):
        if not isinstance(payload[name], str) or _SHA256.fullmatch(payload[name]) is None:
            raise ReleaseSigningError(f"invalid signed {name.replace('_', ' ')}")
    signature = _decode_base64(envelope["signature"], "RSA release signature")
    _verify_rsa_signature(trusted_keys[identity], payload_bytes, signature)

    raw_pointer = pointer.read_bytes() if pointer_bytes is None else pointer_bytes
    raw_manifest = manifest.read_bytes()
    for description, raw, length_name, hash_name in (
        ("release pointer", raw_pointer, "pointer_bytes", "pointer_sha256"),
        ("release manifest", raw_manifest, "manifest_bytes", "manifest_sha256"),
    ):
        if len(raw) != payload[length_name]:
            raise ReleaseSigningError(f"{description} length differs from signed bytes")
        actual = hashlib.sha256(raw).hexdigest()
        if not hmac.compare_digest(actual, payload[hash_name]):
            raise ReleaseSigningError(f"{description} SHA-256 differs from signed bytes")
    return {
        "payload": payload,
        "pointer_bytes": raw_pointer,
        "manifest_bytes": raw_manifest,
    }


__all__ = [
    "ALGORITHM",
    "LIFECYCLE_TRUST_SCHEMA",
    "PAYLOAD_SCHEMA",
    "PUBLICATION_PAYLOAD_SCHEMA",
    "SIGNATURE_SCHEMA",
    "TRUST_SCHEMA",
    "ReleaseSigningError",
    "canonical_json",
    "decode_json",
    "decode_trust_policy",
    "load_trust_anchor",
    "load_trust_policy",
    "sign_release_manifest",
    "sign_release_publication",
    "verify_release_manifest",
    "verify_release_publication",
]
