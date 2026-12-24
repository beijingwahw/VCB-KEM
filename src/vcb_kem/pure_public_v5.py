"""VCB-KEM v0.5 pure-public research profile.

This profile changes only the private implicit-rejection seed.  The seed is
generated inside the decapsulation key and is never shared with the sender.
It is 64 bytes so the secret-prefix QROM term is based on 512 bits.  The
profile is deliberately separate from :mod:`vcb_kem.kem` because its key
format and domain separator are different.

The PKE and ciphertext format remain the v0.4 primitives.  Coins, valid-key
hashing and rejection use separate v0.5 domains.  This module is research code
and has no production or constant-time guarantee at the Python boundary.
"""

from __future__ import annotations

import hashlib
import hmac
import secrets

from . import pke
from .kem import EK_HASH_OFFSET, SECRET_BYTES
from .params import CIPHERTEXT_SIZE, DK_SIZE, EK_SIZE, MESSAGE_BYTES, SHARED_KEY_BYTES

VERSION_DOMAIN = b"VCB-KEM-1024/v0.5"
REJECT_SEED_BYTES = 64
COMPACT_SEED_BYTES = 32 + REJECT_SEED_BYTES
DK_V5_SIZE = DK_SIZE + REJECT_SEED_BYTES - 32


def _validate_seed(seed: bytes, name: str) -> None:
    if type(seed) is not bytes:
        raise TypeError(f"{name} must be bytes")
    if len(seed) != REJECT_SEED_BYTES:
        raise ValueError(f"{name} must contain exactly {REJECT_SEED_BYTES} bytes")


def _validate_dk(dk: bytes) -> None:
    if type(dk) is not bytes:
        raise TypeError("decapsulation key must be bytes")
    if len(dk) != DK_V5_SIZE:
        raise ValueError("incorrect v0.5 decapsulation key length")


def _validate_ciphertext(ciphertext: bytes) -> None:
    if type(ciphertext) is not bytes:
        raise TypeError("ciphertext must be bytes")
    if len(ciphertext) != CIPHERTEXT_SIZE:
        raise ValueError("incorrect ciphertext length")


def _reject(z: bytes, ciphertext: bytes) -> bytes:
    _validate_seed(z, "z")
    _validate_ciphertext(ciphertext)
    return hashlib.shake_256(VERSION_DOMAIN + b"/J" + z + ciphertext).digest(SHARED_KEY_BYTES)


def _key_hash(ek: bytes) -> bytes:
    if type(ek) is not bytes or len(ek) != EK_SIZE:
        raise ValueError("incorrect v0.5 encapsulation key length")
    return hashlib.sha3_256(VERSION_DOMAIN + b"/H" + b"ek" + ek).digest()


def _derive_key(message: bytes, ciphertext: bytes) -> bytes:
    pke._validate_seed(message, "message")
    _validate_ciphertext(ciphertext)
    return hashlib.shake_256(VERSION_DOMAIN + b"/KDF" + message + ciphertext).digest(SHARED_KEY_BYTES)


def keygen_deterministic(d: bytes, z: bytes) -> tuple[bytes, bytes]:
    pke._validate_seed(d, "d")
    _validate_seed(z, "z")
    ek, secret = pke.generate_key(d)
    dk = secret + ek + _key_hash(ek) + z
    if len(ek) != EK_SIZE or len(dk) != DK_V5_SIZE:
        raise AssertionError("incorrect v0.5 key size")
    return ek, dk


def expand_seed(seed: bytes) -> tuple[bytes, bytes]:
    if type(seed) is not bytes:
        raise TypeError("v0.5 seed must be bytes")
    if len(seed) != COMPACT_SEED_BYTES:
        raise ValueError(f"v0.5 seed must contain exactly {COMPACT_SEED_BYTES} bytes")
    return keygen_deterministic(seed[:32], seed[32:])


def keygen_compact() -> tuple[bytes, bytes]:
    seed = secrets.token_bytes(COMPACT_SEED_BYTES)
    ek, _ = expand_seed(seed)
    return ek, seed


def keygen() -> tuple[bytes, bytes]:
    return keygen_deterministic(secrets.token_bytes(32), secrets.token_bytes(REJECT_SEED_BYTES))


def encaps_deterministic(ek: bytes, message: bytes) -> tuple[bytes, bytes]:
    pke._validate_seed(message, "message")
    coins = pke.derive_coins(_key_hash(ek), message)
    ciphertext = pke.encrypt(ek, message, coins)
    shared_key = _derive_key(message, ciphertext)
    if len(shared_key) != SHARED_KEY_BYTES:
        raise AssertionError("incorrect shared key size")
    return ciphertext, shared_key


def encaps(ek: bytes) -> tuple[bytes, bytes]:
    return encaps_deterministic(ek, secrets.token_bytes(MESSAGE_BYTES))


def decaps(dk: bytes, ciphertext: bytes) -> bytes:
    _validate_dk(dk)
    _validate_ciphertext(ciphertext)
    secret = dk[:SECRET_BYTES]
    ek = dk[SECRET_BYTES:EK_HASH_OFFSET]
    ek_hash = dk[EK_HASH_OFFSET:EK_HASH_OFFSET + 32]
    z = dk[EK_HASH_OFFSET + 32:]
    if not hmac.compare_digest(ek_hash, _key_hash(ek)):
        raise ValueError("invalid v0.5 decapsulation key hash")
    message = pke.decrypt(secret, ciphertext)
    coins = pke.derive_coins(ek_hash, message)
    regenerated = pke.encrypt(ek, message, coins)
    match = int(hmac.compare_digest(regenerated, ciphertext))
    valid = _derive_key(message, ciphertext)
    reject = _reject(z, ciphertext)
    return pke.select_key(valid, reject, match)


def decaps_from_seed(seed: bytes, ciphertext: bytes) -> bytes:
    _validate_ciphertext(ciphertext)
    _, dk = expand_seed(seed)
    return decaps(dk, ciphertext)


def check_keypair(ek: bytes, dk: bytes, *, seed: bytes | None = None) -> None:
    _validate_dk(dk)
    if type(ek) is not bytes or len(ek) != EK_SIZE:
        raise ValueError("incorrect v0.5 encapsulation key length")
    if not hmac.compare_digest(ek, dk[SECRET_BYTES:EK_HASH_OFFSET]):
        raise ValueError("encapsulation key does not match v0.5 decapsulation key")
    if seed is not None:
        restored, reconstructed = expand_seed(seed)
        if not hmac.compare_digest(ek, restored) or not hmac.compare_digest(dk, reconstructed):
            raise ValueError("decapsulation key does not match v0.5 seed")
    ciphertext, shared_key = encaps(ek)
    if not hmac.compare_digest(shared_key, decaps(dk, ciphertext)):
        raise ValueError("VCB v0.5 key pair consistency check failed")
