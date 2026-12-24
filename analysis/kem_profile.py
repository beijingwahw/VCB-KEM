"""Local wall-clock measurements of the v0.4 KEM using public test inputs."""

import argparse
import hashlib
import json
from pathlib import Path
import statistics
import sys
import time

from vcb_kem import _native, kem, pke

ROOT = Path(__file__).resolve().parents[1]


def profile(rounds: int, warmup: int) -> dict:
    if rounds < 1 or warmup < 0:
        raise ValueError("rounds must be positive and warmup nonnegative")
    raw = (ROOT / "tests/vectors/kem.json").read_bytes()
    kat = json.loads(raw)
    d, z, m = (bytes.fromhex(kat[name]) for name in ("d", "z", "message"))
    ek, dk = kem.keygen_deterministic(d, z)
    ct, ss = kem.encaps_deterministic(ek, m)
    for name, value in (("ek", ek), ("dk", dk), ("ciphertext", ct)):
        if hashlib.sha256(value).hexdigest() != kat[name + "_sha256"]:
            raise RuntimeError(f"v0.4 {name} known-answer mismatch")
    if ss.hex() != kat["shared_key"]:
        raise RuntimeError("v0.4 shared key mismatch")
    operations = {
        "keygen": (lambda: kem.keygen_deterministic(d, z), (ek, dk)),
        "encaps": (lambda: kem.encaps_deterministic(ek, m), (ct, ss)),
        "decaps": (lambda: kem.decaps(dk, ct), ss),
    }
    if hasattr(kem, "decaps_from_seed"):
        seed = d + z
        operations["decaps_from_seed"] = (lambda: kem.decaps_from_seed(seed, ct), ss)
    samples = {name: [] for name in operations}
    for i in range(-warmup, rounds):
        for name, (call, expected) in operations.items():
            start = time.perf_counter_ns()
            actual = call()
            elapsed = time.perf_counter_ns() - start
            if actual != expected:
                raise RuntimeError(f"{name} known-answer mismatch")
            del actual
            if i >= 0:
                samples[name].append(elapsed)
    metadata = _native.native_metadata(pke._native_module())
    return {
        "schema": "vcb-kem-v04-profile-v1",
        "scope": "public KAT, warm process, wall clock, deterministic calls, no OS RNG",
        "target": metadata["target_id"],
        "python": sys.version,
        "compiler": metadata["compiler"]["family"],
        "pke_source_sha256": metadata["source"]["sha256"],
        "pke_binary_sha256": metadata["loaded_binary"]["sha256"],
        "python_source_sha256": metadata["python_sha256"],
        "kat_sha256": hashlib.sha256(raw).hexdigest(),
        "warmup": warmup,
        "rounds": rounds,
        "median_ms": {k: statistics.median(v) / 1e6 for k, v in samples.items()},
        "samples_ns": samples,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=51)
    parser.add_argument("--warmup", type=int, default=5)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    result = profile(args.rounds, args.warmup)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(result, stream, indent=2)
        stream.write("\n")
    print(json.dumps(result["median_ms"], indent=2))


if __name__ == "__main__":
    main()
