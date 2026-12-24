import hmac
import secrets

from . import pke
from .params import (
    CIPHERTEXT_SIZE,
    DK_SIZE,
    EK_SIZE,
    MESSAGE_BYTES,
    SEED_SIZE,
    SHARED_KEY_BYTES,
)
from .randomness import hash_h

SECRET_BYTES = pke.POLY_VECTOR_BYTES
EK_HASH_OFFSET = SECRET_BYTES + EK_SIZE


def keygen_deterministic(d: bytes, z: bytes) -> tuple[bytes, bytes]:
    pke._validate_seed(d, "d")
    pke._validate_seed(z, "z")
    ek, secret = pke.generate_key(d)
    dk = secret + ek + hash_h(b"ek", ek) + z
    if len(ek) != EK_SIZE or len(dk) != DK_SIZE:
        raise AssertionError("incorrect key size")
    return ek, dk


def keygen() -> tuple[bytes, bytes]:
    return keygen_deterministic(secrets.token_bytes(32), secrets.token_bytes(32))


def expand_seed(seed: bytes) -> tuple[bytes, bytes]:
    """Reconstruct the v0.4 (ek, dk) pair from a secret 64-byte d || z."""
    if not isinstance(seed, bytes):
        raise TypeError("VCB seed must be bytes")
    if len(seed) != SEED_SIZE:
        raise ValueError("VCB seed must contain exactly 64 bytes")
    return keygen_deterministic(seed[:32], seed[32:])


def keygen_compact() -> tuple[bytes, bytes]:
    """Return (ek, secret seed). The seed needs the same protection as dk."""
    seed = secrets.token_bytes(SEED_SIZE)
    ek, _ = expand_seed(seed)
    return ek, seed


def encaps_deterministic(ek: bytes, message: bytes) -> tuple[bytes, bytes]:
    pke._validate_seed(message, "message")
    coins = pke.derive_coins(hash_h(b"ek", ek), message)
    ciphertext = pke.encrypt(ek, message, coins)
    shared_key = pke.derive_key(message, ciphertext)
    if len(shared_key) != SHARED_KEY_BYTES:
        raise AssertionError("incorrect shared key size")
    return ciphertext, shared_key


def encaps(ek: bytes) -> tuple[bytes, bytes]:
    return encaps_deterministic(ek, secrets.token_bytes(MESSAGE_BYTES))


def _validate_dk(dk: bytes) -> None:
    if not isinstance(dk, bytes):
        raise TypeError("decapsulation key must be bytes")
    if len(dk) != DK_SIZE:
        raise ValueError("incorrect decapsulation key length")


def _validate_ciphertext(ciphertext: bytes) -> None:
    if not isinstance(ciphertext, bytes):
        raise TypeError("ciphertext must be bytes")
    if len(ciphertext) != CIPHERTEXT_SIZE:
        raise ValueError("incorrect ciphertext length")


def decaps(dk: bytes, ciphertext: bytes) -> bytes:
    _validate_dk(dk)
    _validate_ciphertext(ciphertext)
    secret = dk[:SECRET_BYTES]
    ek = dk[SECRET_BYTES:EK_HASH_OFFSET]
    ek_hash = dk[EK_HASH_OFFSET:EK_HASH_OFFSET + 32]
    z = dk[EK_HASH_OFFSET + 32:]
    if not hmac.compare_digest(ek_hash, hash_h(b"ek", ek)):
        raise ValueError("invalid decapsulation key hash")
    message = pke.decrypt(secret, ciphertext)
    coins = pke.derive_coins(ek_hash, message)
    regenerated = pke.encrypt(ek, message, coins)
    match = int(hmac.compare_digest(regenerated, ciphertext))
    return pke.finish(message, ciphertext, z, match)


def decaps_from_seed(seed: bytes, ciphertext: bytes) -> bytes:
    """Re-expand on each call. Use decaps with an expanded key for reuse."""
    _validate_ciphertext(ciphertext)
    _, dk = expand_seed(seed)
    return decaps(dk, ciphertext)


def check_keypair(ek: bytes, dk: bytes, *, seed: bytes | None = None) -> None:
    """Raise on inconsistent local keys. A fresh pairwise test alone cannot check z."""
    if not isinstance(ek, bytes):
        raise TypeError("encapsulation key must be bytes")
    _validate_dk(dk)
    if len(ek) != EK_SIZE or not hmac.compare_digest(ek, dk[SECRET_BYTES:EK_HASH_OFFSET]):
        raise ValueError("encapsulation key does not match decapsulation key")
    if seed is not None:
        _, reconstructed = expand_seed(seed)
        if not hmac.compare_digest(dk, reconstructed):
            raise ValueError("decapsulation key does not match seed")
    ciphertext, shared_key = encaps(ek)
    if not hmac.compare_digest(shared_key, decaps(dk, ciphertext)):
        raise ValueError("VCB key pair consistency check failed")
