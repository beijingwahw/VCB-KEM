import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from vcb_kem.kem import decaps, encaps_deterministic, keygen_deterministic


def main() -> None:
    d = bytes(range(32))
    z = bytes(range(32, 64))
    message = bytes(reversed(range(32)))
    ek, dk = keygen_deterministic(d, z)
    ciphertext, shared_key = encaps_deterministic(ek, message)
    tampered = bytearray(ciphertext)
    tampered[0] ^= 1
    fallback = decaps(dk, bytes(tampered))
    document = {
        "source": "project-generated",
        "description": "Deterministic VCB-KEM-1024 v0.4 known-answer test; not a NIST vector or security certification.",
        "d": d.hex(),
        "z": z.hex(),
        "message": message.hex(),
        "ek_size": len(ek),
        "dk_size": len(dk),
        "ek_sha256": hashlib.sha256(ek).hexdigest(),
        "dk_sha256": hashlib.sha256(dk).hexdigest(),
        "ciphertext": ciphertext.hex(),
        "ciphertext_sha256": hashlib.sha256(ciphertext).hexdigest(),
        "shared_key": shared_key.hex(),
        "tamper": {"offset": 0, "xor": 1, "fallback_key": fallback.hex()},
    }
    target = ROOT / "tests" / "vectors" / "kem.json"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(json.dumps(document, indent=2) + "\n", encoding="utf-8")
    print(target.relative_to(ROOT))


if __name__ == "__main__":
    main()
