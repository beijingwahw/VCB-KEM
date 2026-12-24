"""Research-only VCB-KEM reference implementation."""

from .kem import check_keypair, decaps, decaps_from_seed, encaps, expand_seed, keygen, keygen_compact
from .params import CIPHERTEXT_SIZE, DK_SIZE, EK_SIZE, SEED_SIZE

__all__ = [
    "CIPHERTEXT_SIZE", "DK_SIZE", "EK_SIZE", "SEED_SIZE", "check_keypair",
    "decaps", "decaps_from_seed", "encaps", "expand_seed", "keygen", "keygen_compact",
]
__version__ = "0.4.0"
