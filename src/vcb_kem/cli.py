import argparse
import hashlib

from .kem import decaps, decaps_from_seed, encaps_deterministic, expand_seed

# SHA-256(ek || dk || c || ss || reject) for tests/vectors/kem.json, all fixed sizes.
_V04_KAT = "b9f1d83d87c936585bd2ee3c3cfd6b590949103b359efaffb17dce7d71135b29"


def self_test() -> None:
    seed = bytes(range(64))
    message = bytes(reversed(range(32)))
    ek, dk = expand_seed(seed)
    ciphertext, shared_key = encaps_deterministic(ek, message)
    if decaps(dk, ciphertext) != shared_key:
        raise RuntimeError("KEM roundtrip self-test failed")
    tampered = bytearray(ciphertext)
    tampered[0] ^= 1
    rejected = decaps_from_seed(seed, bytes(tampered))
    if hashlib.sha256(ek + dk + ciphertext + shared_key + rejected).hexdigest() != _V04_KAT:
        raise RuntimeError("KEM v0.4 known-answer self-test failed")
    print("research KEM self-test passed; not a security validation")


def main() -> None:
    parser = argparse.ArgumentParser(prog="vcb-kem")
    subparsers = parser.add_subparsers(dest="command", required=True)
    subparsers.add_parser("self-test")
    args = parser.parse_args()
    if args.command == "self-test":
        self_test()


if __name__ == "__main__":
    main()
