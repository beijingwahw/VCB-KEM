"""Opt-in research profile with a separate shared secret. See docs/psk.md.

No mode negotiation or fallback. Pin the profile externally and provision a
fresh, uniformly random 64-byte secret per key pair. Never use a password or
a KEM seed. Python cannot guarantee constant-time handling or erasure.
"""

from dataclasses import dataclass, field
import hashlib
import secrets

from . import kem
from .params import DOMAIN, SHARED_KEY_BYTES

PSK_BYTES = 64
MASK_DOMAIN = DOMAIN + b"/PSK512/v1"


@dataclass(frozen=True, slots=True, eq=False)
class SharedSecret:
    material: bytes = field(repr=False)

    def __post_init__(self):
        if type(self.material) is not bytes:
            raise TypeError("PSK material must be bytes")
        if len(self.material) != PSK_BYTES:
            raise ValueError("expected 64 bytes of independent PSK material")

    @classmethod
    def generate(cls):
        return cls(secrets.token_bytes(PSK_BYTES))


def _require_psk(psk: SharedSecret) -> None:
    if type(psk) is not SharedSecret:
        raise TypeError("expected a separately provisioned SharedSecret")


def _combine(psk: SharedSecret, ct: bytes, base: bytes) -> bytes:
    h = hashlib.shake_256(MASK_DOMAIN)
    h.update(psk.material)
    h.update(ct)
    mask = h.digest(SHARED_KEY_BYTES)
    return bytes(a ^ b for a, b in zip(base, mask, strict=True))


def encaps(ek: bytes, *, psk: SharedSecret) -> tuple[bytes, bytes]:
    _require_psk(psk)
    ct, base = kem.encaps(ek)
    return ct, _combine(psk, ct, base)


def decaps(dk: bytes, ciphertext: bytes, *, psk: SharedSecret) -> bytes:
    _require_psk(psk)
    base = kem.decaps(dk, ciphertext)
    return _combine(psk, ciphertext, base)
