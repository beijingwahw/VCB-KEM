"""Exact MLWE-hybrid reduction accounting for pure-public v0.5.

The module composes explicit distinguisher upper bounds. It does not estimate
MLWE hardness or substitute attack costs for a distinguishing advantage.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__" and not __package__:
    sys.path[:0] = [str(ROOT), str(ROOT / "src")]

from analysis.pure_public_v5 import ten_thousand
from analysis.qrom import probability


def symbolic_resource_scenario():
    return ten_thousand()


def symbolic_reduction():
    return reduction(None, None)


def reduction(alpha4: Fraction | None, alpha88: Fraction | None) -> dict[str, object]:
    if (alpha4 is None) != (alpha88 is None):
        raise ValueError("provide both MLWE gaps or neither")
    if alpha4 is not None:
        for a in (alpha4, alpha88):
            if not isinstance(a, Fraction) or not 0 <= a <= 1:
                raise ValueError("MLWE bounds must be Fractions in [0,1]")
    formula = "84*U4(resources4) + U88(resources88)"
    return {
        "single_column_hybrids": 84, "joint_88_row_hybrids": 1,
        "alpha4": "uninstantiated U4(resources4)" if alpha4 is None else str(alpha4),
        "alpha88": "uninstantiated U88(resources88)" if alpha88 is None else str(alpha88),
        "vcb_cpa_gap": formula if alpha4 is None else str(84 * alpha4 + alpha88),
        "formula": formula,
        "resources": {
            "single_column": "R4+(A)", "joint_88_row": "R88+(A)",
            "definition": "docs/qrom.md section 6",
            "coverage": "derived experiments including extractor, columns, encoding and auxiliary-oracle simulation",
        },
        "statement": "U4 and U88 are external hypotheses. Resource costs are not evaluated here.",
    }


def profile(alpha4=None, alpha88=None):
    hybrid = reduction(alpha4, alpha88)
    scenario = ten_thousand(alpha4=alpha4, alpha88=alpha88)
    if alpha4 is not None and hybrid["vcb_cpa_gap"] != scenario["hybrid_gap"]:
        raise ValueError("inconsistent hybrid and QROM inputs")
    return {
        "schema": "vcb-pure-public-v5-mlwe-reduction-v2",
        "profile": "pure public v0.5", "mode": scenario["mode"],
        "reduction": hybrid, "resource_scenario": scenario,
        "formal_theorem": "VCB.MLWEResourceProfile.hybrid_gap",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--alpha4", type=probability)
    parser.add_argument("--alpha88", type=probability)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if (args.alpha4 is None) != (args.alpha88 is None):
        parser.error("--alpha4 and --alpha88 must be provided together")
    result = profile(args.alpha4, args.alpha88)
    text = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text, encoding="utf-8", newline="\n")
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
