"""End-to-end wall time of successful v0.5 calls on a public test key only.

Use the actual OS random source. Public test ciphertexts allow later functional
replay. Do not supply user keys, messages or external ciphertexts to this tool.
"""
from __future__ import annotations

import argparse
import csv
from datetime import datetime, timezone
import hashlib
import io
import json
from pathlib import Path
import platform
import statistics
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__" and not __package__:
    sys.path[:0] = [str(ROOT), str(ROOT / "src")]

from analysis.pke_native_timing import _native_binaries
from analysis.side_channel_contract import RESULTS, TARGETS, check_binary, digest, require
from vcb_kem import pke, pure_public_v5 as v5

ROUNDS, WARMUP = 128, 4
PATHS = ("encaps", "decaps", "decaps_from_seed", "encaps_deterministic")
HEADER = ["round", "public_test_ciphertext", "expected_key_sha256"]
for name in PATHS:
    HEADER.extend([name + "_ns", name + "_key_sha256"])
BASE = "pure-public-v5-paths"
VECTOR = ROOT / "tests/vectors/kem.json"


def sources():
    paths = [Path(__file__), VECTOR, ROOT / "analysis/pke_native_timing.py",
             ROOT / "scripts/build_native.py"]
    for pattern in ("*.py", "*.c", "*.h"):
        paths.extend((ROOT / "src/vcb_kem").glob(pattern))
    return {path.relative_to(ROOT).as_posix(): digest(path.read_bytes()) for path in sorted(paths)}


def fixture():
    vector = json.loads(VECTOR.read_bytes())
    seed = bytes.fromhex(vector["d"]) + b"\x40" * 64
    ek, dk = v5.expand_seed(seed)
    ct, key = v5.encaps_deterministic(ek, bytes.fromhex(vector["message"]))
    require(digest(ct) == "3ee554998e8c39d61aa034afcea03b776e6c8b43a1757ac3dc8da068ab9f615c"
            and key.hex() == "287ecd850e72e3efa7aa174744bcc8bfbe830c42bde4ff9053a7fafb6c921be4",
            "v0.5 known answer")
    # Rejection is only a functional known-answer check, outside all timers.
    changed = bytes([ct[0] ^ 1]) + ct[1:]
    expected = hashlib.shake_256(b"VCB-KEM-1024/v0.5/J" + seed[32:] + changed).digest(32)
    require(v5.decaps(dk, changed) == expected == v5.decaps_from_seed(seed, changed), "reject KAT")
    return seed, ek, dk


def reference(ek, dk, ct):
    """Independent framing and hashes, sharing the native PKE primitive."""
    require(len(ct) == v5.CIPHERTEXT_SIZE, "v0.5 ciphertext length")
    message = pke.decrypt(dk[:v5.SECRET_BYTES], ct)
    ek_hash = hashlib.sha3_256(b"VCB-KEM-1024/v0.5/Hek" + ek).digest()
    coins = hashlib.sha3_256(b"VCB-KEM-1024/v0.4/G" + ek_hash + message).digest()
    require(pke.encrypt(ek, message, coins) == ct, "public vector reencryption")
    return message, hashlib.shake_256(b"VCB-KEM-1024/v0.5/KDF" + message + ct).digest(32)


def timed(call, *args):
    begin = time.perf_counter_ns()
    output = call(*args)
    elapsed = time.perf_counter_ns() - begin
    require(elapsed > 0, "nonpositive elapsed time")
    return elapsed, output


def round_trip(keys, index):
    seed, ek, dk = keys
    enc_ns, (ct, sent) = timed(v5.encaps, ek)
    dec_ns, received = timed(v5.decaps, dk, ct)
    seed_ns, restored = timed(v5.decaps_from_seed, seed, ct)
    message, expected = reference(ek, dk, ct)
    det_ns, (again, repeated) = timed(v5.encaps_deterministic, ek, message)
    require(ct == again and expected == sent == received == restored == repeated, "v0.5 round trip")
    return [index, ct.hex(), digest(expected), enc_ns, digest(sent), dec_ns, digest(received),
            seed_ns, digest(restored), det_ns, digest(repeated)]


def summaries(samples):
    return {name: {"count": len(xs), "minimum_ns": min(xs), "sum_ns": sum(xs),
                   "maximum_ns": max(xs), "mean_ns": statistics.mean(xs),
                   "median_ns": statistics.median(xs)}
            for name, xs in samples.items()}


def capture(target):
    compiler = TARGETS[target]
    require(sys._is_gil_enabled() is (compiler == "msvc"), "unexpected GIL state")
    before = sources()
    keys = fixture()
    binaries = _native_binaries()
    for name, binary in binaries.items():
        check_binary(binary, compiler, name)
    for index in range(WARMUP):
        round_trip(keys, index)
    now = datetime.now(timezone.utc).isoformat()
    rows = [round_trip(keys, index) for index in range(ROUNDS)]
    require(len({row[1] for row in rows}) == ROUNDS, "duplicate test ciphertext")
    require(sources() == before and binaries == _native_binaries(), "build changed during capture")
    require(sys._is_gil_enabled() is (compiler == "msvc"), "GIL state changed")
    stream = io.StringIO(newline="")
    writer = csv.writer(stream, lineterminator="\n")
    writer.writerow(HEADER)
    writer.writerows(rows)
    raw = stream.getvalue().encode("ascii")
    samples = {name: [row[3 + 2*i] for row in rows] for i, name in enumerate(PATHS)}
    report = {
        "schema": "vcb-public-v5-paths-v1", "target": target, "start_utc": now,
        "python": sys.version, "kernel": platform.release(), "gil_enabled": sys._is_gil_enabled(),
        "interpreter_sha256": digest(Path(sys.executable).read_bytes()),
        "source_sha256": before, "binaries": binaries, "csv_sha256": digest(raw),
        "rounds": ROUNDS, "warmup": WARMUP, "timer": "perf_counter_ns",
        "rng": "v5.encaps with unmodified system randomness", "paths": list(PATHS),
        "statistics": summaries(samples),
        "scope": "Public test key, successful API calls in fixed order. No leakage or security inference.",
    }
    directory = RESULTS if compiler == "msvc" else RESULTS / target
    directory.mkdir(parents=True, exist_ok=True)
    (directory / (BASE + ".csv")).write_bytes(raw)
    (directory / (BASE + ".json")).write_text(json.dumps(report, indent=2) + "\n",
                                               encoding="utf-8", newline="\n")
    print(target, ROUNDS, "rounds,", len(PATHS) * ROUNDS, "successful calls")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=TARGETS)
    capture(parser.parse_args().target)
