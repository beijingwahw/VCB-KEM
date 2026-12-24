"""Compose the ideal-XOF QROM bound with a fixed-SHAKE distance witness."""

from __future__ import annotations

import argparse
import hashlib
import json
from fractions import Fraction
from pathlib import Path
import sys

if __name__ == "__main__" and not __package__:
    sys.path[:0] = [str(Path(__file__).resolve().parents[1]), str(Path(__file__).resolve().parents[1] / "src")]
from analysis.qrom import probability

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / "analysis/results/qrom-pure-public-v5.json"


def compose(epsilon: Fraction, base_path: Path = BASE) -> dict[str, object]:
    if not isinstance(epsilon, Fraction) or not 0 <= epsilon <= 1:
        raise ValueError("epsilon_xof must be a Fraction in [0,1]")
    from analysis.pure_public_v5 import ten_thousand
    data = base_path.read_bytes()
    base = json.loads(data)
    if "raw_upper" not in base:
        raise ValueError("base QROM report must contain raw_upper")
    limits = base["resource_limits"]
    replay = ten_thousand(width=limits["logical_width"], depth=limits["quantum_layers"],
                          classical=limits["classical_calls"], pre=limits["pre_challenge_decaps"],
                          decaps=limits["total_decaps"], alpha4=Fraction(base["alpha4"]),
                          alpha88=Fraction(base["alpha88"]))
    if replay != base:
        raise ValueError("base QROM report does not match its inputs")
    ideal = Fraction(base["raw_upper"])
    final = min(Fraction(1, 2), ideal + epsilon)
    return {
        "schema": "vcb-fixed-xof-qrom-bridge-v1",
        "formal_theorem": "VCB.XOF.fixed_bridge_ind_cca",
        "base_report": {
            "path": base_path.relative_to(ROOT).as_posix(),
            "sha256": hashlib.sha256(data).hexdigest(),
            "theorem": base.get("formal_theorem"),
        },
        "ideal_qrom_advantage": str(ideal),
        "epsilon_xof": str(epsilon),
        "fixed_shake_advantage": str(final),
        "nontrivial_under_2^-64": final < Fraction(1, 2**64),
        "interpretation": "Conditional composition. epsilon_xof is an external fixed-SHAKE versus ideal-XOF distance witness.",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--epsilon-xof", type=probability, required=True)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = compose(args.epsilon_xof)
    text = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text, encoding="utf-8", newline="\n")
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
