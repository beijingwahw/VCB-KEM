"""FIPS 203 reference interfaces. The module-level API defaults to ML-KEM-1024."""

from .mlkem import (
    CIPHERTEXT_SIZE,
    CT_SIZE,
    DK_SIZE,
    EK_SIZE,
    ML_KEM_512,
    ML_KEM_768,
    ML_KEM_1024,
    SHARED_KEY_SIZE,
    decaps,
    encaps,
    keygen,
)

__all__ = [
    "CIPHERTEXT_SIZE",
    "CT_SIZE",
    "DK_SIZE",
    "EK_SIZE",
    "ML_KEM_512",
    "ML_KEM_768",
    "ML_KEM_1024",
    "SHARED_KEY_SIZE",
    "decaps",
    "encaps",
    "keygen",
]
