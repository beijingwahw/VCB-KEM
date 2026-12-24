from __future__ import annotations

import argparse
from collections.abc import Callable
from datetime import datetime, timezone
import json
import os
import platform
import statistics
import sys
import time
import tracemalloc
from pathlib import Path

from analysis.platform_metadata import platform_document as _platform_document, processor_document as _processor_document

ROOT = Path(__file__).resolve().parent.parent
_source_override = os.environ.get("VCB_SOURCE_ROOT")
SOURCE_ROOT = Path(_source_override) if _source_override else ROOT / "src"
if not SOURCE_ROOT.is_absolute():
    SOURCE_ROOT = ROOT / SOURCE_ROOT
sys.path.insert(0, str(SOURCE_ROOT.resolve()))

from mlkem_ref import decaps as mlkem_decaps
from mlkem_ref import encaps as mlkem_encaps
from mlkem_ref import keygen as mlkem_keygen
from vcb_kem.kem import decaps as vcb_decaps
from vcb_kem.kem import encaps_deterministic as vcb_encaps
from vcb_kem.kem import keygen_deterministic as vcb_keygen


def timing(operation: Callable[[], object], warmup: int, iterations: int) -> dict[str, float | int]:
    for _ in range(warmup):
        operation()
    samples = []
    for _ in range(iterations):
        started = time.perf_counter_ns()
        operation()
        samples.append((time.perf_counter_ns() - started) / 1e6)
    return {
        "iterations": iterations,
        "median_ms": statistics.median(samples),
        "mean_ms": statistics.mean(samples),
        "min_ms": min(samples),
        "max_ms": max(samples),
    }


def allocation_peak(operation: Callable[[], object]) -> int:
    tracemalloc.start()
    operation()
    _, peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    return peak


def measure_scheme(name: str, keygen, encaps, decaps, warmup: int, iterations: int) -> dict[str, object]:
    started = time.perf_counter()
    ek, dk = keygen()
    ciphertext, shared_key = encaps(ek)
    if decaps(dk, ciphertext) != shared_key:
        raise RuntimeError(f"{name} benchmark roundtrip failed")
    operations = {
        "keygen": (keygen, [ek, dk]),
        "encaps": (lambda: encaps(ek), [ciphertext, shared_key]),
        "decaps": (lambda: decaps(dk, ciphertext), [shared_key]),
    }
    result = {
        "sizes": {
            "encapsulation_key": len(ek),
            "decapsulation_key": len(dk),
            "ciphertext": len(ciphertext),
            "shared_key": len(shared_key),
        },
        "setup_seconds": time.perf_counter() - started,
    }
    for operation, (function, retained) in operations.items():
        result[operation] = timing(function, warmup, iterations)
        result[operation]["allocation_peak_bytes"] = allocation_peak(function)
        result[operation]["retained_output_bytes"] = sum(len(value) for value in retained)
    return result


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--warmup", type=int, default=2)
    parser.add_argument("--iterations", type=int, default=12)
    parser.add_argument("--output", type=Path, default=ROOT / "analysis" / "results" / "benchmark.json")
    args = parser.parse_args()
    if args.warmup < 0 or args.iterations < 1:
        parser.error("warmup must be nonnegative and iterations positive")
    from analysis import side_channel as common
    common._verify_baseline_source()
    d = bytes(range(32))
    z = bytes(range(32, 64))
    message = bytes(reversed(range(32)))
    results = {
        "vcb_v02": measure_scheme(
            "VCB v0.2",
            lambda: vcb_keygen(d, z),
            lambda ek: vcb_encaps(ek, message),
            vcb_decaps,
            args.warmup,
            args.iterations,
        ),
        "mlkem_1024": measure_scheme(
            "ML-KEM-1024",
            lambda: mlkem_keygen(d, z),
            lambda ek: mlkem_encaps(ek, message),
            mlkem_decaps,
            args.warmup,
            args.iterations,
        ),
    }
    comparison = {}
    for operation in ("keygen", "encaps", "decaps"):
        comparison[operation] = {
            "vcb_to_mlkem_median_ratio": results["vcb_v02"][operation]["median_ms"] / results["mlkem_1024"][operation]["median_ms"],
            "vcb_to_mlkem_allocation_ratio": results["vcb_v02"][operation]["allocation_peak_bytes"] / results["mlkem_1024"][operation]["allocation_peak_bytes"],
        }
    document = {
        "status": "same-language research reference benchmarks; not optimized or production performance",
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "python": sys.version,
        "platform": _platform_document(),
        "machine": platform.machine(),
        "processor": _processor_document(),
        "warmup": args.warmup,
        "iterations": args.iterations,
        "notes": "Deterministic internal APIs exclude OS RNG cost. tracemalloc measures Python allocation peaks during calls, not total process RSS. Both implementations use high-level Python arithmetic and are not constant-time.",
        "results": results,
        "comparison": comparison,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(document, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(document, indent=2))


if __name__ == "__main__":
    main()
