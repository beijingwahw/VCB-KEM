"""Create a replayable numeric MLWE witness for the QROM composition.

The certificate records the fixed estimator checkout and the exact rational
hybrid values.  A lattice-estimator result is a heuristic hardness assessment,
so it is kept separate from the formal theorem and cannot silently become a
proof of an MLWE upper bound.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from fractions import Fraction
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__" and not __package__:
    sys.path[:0] = [str(ROOT), str(ROOT / "src")]

from analysis.mlwe_reduction import reduction
from analysis.qrom import probability
from analysis.source_manifest import _external_tool_run

ESTIMATOR = ROOT / ".cache" / "lattice-estimator"
EXPECTED_COMMIT = "f31b86fe490ab11abb4a69efa13007583791e10a"


def _source_sha256(path: Path) -> str:
    # A clean checkout may use CRLF on Windows and LF on a Linux runner.
    # Hash the source text with LF, preserving every other byte.
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def _estimator_record() -> dict[str, object]:
    if not ESTIMATOR.is_dir() or not (ESTIMATOR / ".git").exists():
        return {"available": False, "reason": "fixed estimator checkout is absent"}
    # Pass Python's complete environment, including empty Git config values.
    # Windows CRT restoration of an empty value can unset it for child processes.
    commit = _external_tool_run(
        ["git", "-C", str(ESTIMATOR), "rev-parse", "HEAD"],
        check=True, capture_output=True, text=True,
    ).stdout.strip()
    status = _external_tool_run(
        ["git", "-C", str(ESTIMATOR), "status", "--porcelain=v1"],
        check=True, capture_output=True, text=True,
    ).stdout
    return {
        "available": commit == EXPECTED_COMMIT and not status,
        "commit": commit,
        "expected_commit": EXPECTED_COMMIT,
        "clean": not status,
        "source_sha256": _source_sha256(ESTIMATOR / "estimator" / "lwe.py"),
        "source_normalization": "CRLF to LF only",
        "execution": "not run here because the estimator requires SageMath",
    }


def certificate(alpha4: Fraction, alpha88: Fraction) -> dict[str, object]:
    if not all(isinstance(x, Fraction) and 0 <= x <= 1 for x in (alpha4, alpha88)):
        raise ValueError("MLWE witnesses must be Fractions in [0,1]")
    hybrid = reduction(alpha4, alpha88)
    gap = 84 * alpha4 + alpha88
    margin = Fraction(99, 2**256)
    return {
        "schema": "vcb-mlwe-numeric-witness-v1",
        "status": "conditional external witness",
        "formal_theorem": ("VCB.MLWE.public_adaptive_numeric"
                           if alpha4 == alpha88 == Fraction(1, 2**256) else None),
        "alpha4": str(alpha4),
        "alpha88": str(alpha88),
        "joint_gap": str(gap),
        "joint_margin": str(margin),
        "margin_satisfied": gap <= margin,
        "hybrid": hybrid,
        "estimator": _estimator_record(),
        "interpretation": (
            "The rational arithmetic and QROM composition are proved. The two alpha values "
            "remain an externally supplied MLWE distinguishing-advantage witness."
        ),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--alpha4", type=probability, required=True)
    parser.add_argument("--alpha88", type=probability, required=True)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = certificate(args.alpha4, args.alpha88)
    text = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text, encoding="utf-8", newline="\n")
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
