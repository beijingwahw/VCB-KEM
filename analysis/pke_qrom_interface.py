"""Instantiate the typed PKE/QROM boundary on the real v0.5 wrapper.

This is a deterministic runtime witness.  It exercises the actual Python and
native PKE calls through the five operations in ``PKEInterface.lean``.  The
Lean record proves the universal composition once the equations hold.  The
finite vectors here bind the current implementation and do not replace a
whole-program proof for every byte string.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__" and not __package__:
    sys.path[:0] = [str(ROOT), str(ROOT / "src")]

from vcb_kem import pke, pure_public_v5 as v5
from vcb_kem.kem import EK_HASH_OFFSET, SECRET_BYTES


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _coins(ek: bytes, message: bytes) -> bytes:
    return pke.derive_coins(v5._key_hash(ek), message)


def model_enc(ek: bytes, message: bytes, coins: bytes) -> bytes:
    return pke.encrypt(ek, message, coins)


def model_dec(dk: bytes, ciphertext: bytes) -> bytes:
    return pke.decrypt(dk[:SECRET_BYTES], ciphertext)


def model_valid(message: bytes, ciphertext: bytes) -> bytes:
    return v5._derive_key(message, ciphertext)


def model_reject(z: bytes, ciphertext: bytes) -> bytes:
    return v5._reject(z, ciphertext)


def model_encaps(ek: bytes, message: bytes) -> tuple[bytes, bytes]:
    coins = _coins(ek, message)
    ciphertext = model_enc(ek, message, coins)
    return ciphertext, model_valid(message, ciphertext)


def model_decaps(dk: bytes, ciphertext: bytes) -> bytes:
    ek = dk[SECRET_BYTES:EK_HASH_OFFSET]
    z = dk[EK_HASH_OFFSET + 32:]
    message = model_dec(dk, ciphertext)
    regenerated = model_enc(ek, message, _coins(ek, message))
    valid = model_valid(message, ciphertext)
    reject = model_reject(z, ciphertext)
    return pke.select_key(valid, reject, int(regenerated == ciphertext))


def verify() -> dict[str, object]:
    vector = json.loads((ROOT / "tests/vectors/kem.json").read_bytes())
    d = bytes.fromhex(vector["d"])
    z = bytes.fromhex("40" * v5.REJECT_SEED_BYTES)
    ek, dk = v5.expand_seed(d + z)
    messages = [
        bytes.fromhex(vector["message"]),
        bytes(32),
        bytes([255]) * 32,
        bytes(range(32)),
    ]
    rows = []
    for index, message in enumerate(messages):
        actual_ct, actual_ss = v5.encaps_deterministic(ek, message)
        model_ct, model_ss = model_encaps(ek, message)
        if (actual_ct, actual_ss) != (model_ct, model_ss):
            raise ValueError(f"encapsulation interface mismatch at vector {index}")
        if v5.decaps(dk, actual_ct) != model_decaps(dk, actual_ct):
            raise ValueError(f"valid decapsulation interface mismatch at vector {index}")
        tampered = bytearray(actual_ct)
        tampered[index % len(tampered)] ^= 1
        tampered = bytes(tampered)
        if v5.decaps(dk, tampered) != model_decaps(dk, tampered):
            raise ValueError(f"reject decapsulation interface mismatch at vector {index}")
        rows.append({
            "index": index,
            "message_sha256": hashlib.sha256(message).hexdigest(),
            "ciphertext_sha256": hashlib.sha256(actual_ct).hexdigest(),
            "valid_key_sha256": hashlib.sha256(actual_ss).hexdigest(),
            "tampered_ciphertext_sha256": hashlib.sha256(tampered).hexdigest(),
            "valid_match": True,
            "reject_match": True,
        })
    files = {
        name: {"path": path.relative_to(ROOT).as_posix(), "sha256": _sha256(path)}
        for name, path in {
            "wrapper": ROOT / "src/vcb_kem/pure_public_v5.py",
            "pke": ROOT / "src/vcb_kem/pke.py",
            "randomness": ROOT / "src/vcb_kem/randomness.py",
            "native_pke": ROOT / "src/vcb_kem/_pke_native.c",
            "interface_lean": ROOT / "formal/PKEInterface.lean",
        }.items()
    }
    return {
        "schema": "vcb-pke-qrom-interface-witness-v1",
        "formal_interface": "VCB.Interface.Wrapper",
        "status": "deterministic runtime witness",
        "vectors": rows,
        "counts": {"valid": len(rows), "tampered": len(rows)},
        "sources": files,
        "statement": "The typed equations are universally composed in Lean. These vectors bind the current Python/native implementation and do not establish whole-program equivalence for every input.",
    }


def main() -> None:
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = verify()
    text = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text, encoding="utf-8", newline="\n")
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
