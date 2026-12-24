"""Historical floating-point comparison only. See analysis/qrom.py for the current bound.

Queries retains the old derived totals to reproduce archived calculations.
The current theorem uses only its six nonnegative input fields.
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
NORM_ENVELOPE_LOG2 = -159.98181945762246  # Historical calculation, §4.5.
D_ENV_LOG2 = -342.0  # Conservative dyadic bound from correctness-v04.json.
FIXED_MESSAGE_DFR_LOG2 = -142.993144704755


@dataclass(frozen=True)
class Queries:
    q_g: int = 0
    q_h: int = 0
    q_j: int = 0
    q_d: int = 0
    q_rs: int = 0
    q_x: int = 0

    def __post_init__(self):
        for name, value in asdict(self).items():
            if type(value) is not int or value < 0:
                raise ValueError(f"{name} must be a nonnegative integer")

    @property
    def total_h(self):
        return self.q_h + self.q_d + 1

    @property
    def total_g(self):
        return self.q_g + self.q_d + 1 + self.total_h

    @property
    def total_j(self):
        return self.q_j + self.q_d

    @property
    def total_rs(self):
        return self.q_rs + 2

    @property
    def total_x(self):
        return self.q_x + 688 + 108 * (self.total_h + 1)

    @property
    def seed_collision_error(self):
        return 6 * 2**-256

    @property
    def seed_o2h_error(self):
        return 2 * (self.total_rs + 2 * self.total_x) / math.sqrt(2**256 - 3)

    @property
    def seed_error(self):
        return self.seed_collision_error + self.seed_o2h_error


def log2(value: float) -> float:
    return math.log2(value) if value > 0 else -math.inf


def summary(value: float) -> dict[str, float | bool]:
    return {
        "value": value,
        "log2": log2(value),
        "nontrivial_under_half_advantage_convention": value < 0.5,
    }


def qrom_bound(delta: float, epsilon_cpa: float, queries: Queries) -> dict[str, object]:
    reject = 2 * queries.total_j * 2**-128
    correctness = 4 * queries.total_g * math.sqrt(delta)
    wire_cpa = min(0.5, epsilon_cpa + queries.seed_error)
    ow_cpa = min(1.0, 2 * wire_cpa + 2**-256)
    ow_term = 2 * (queries.total_g + queries.total_h) * math.sqrt(ow_cpa)
    return {
        "formula_status": "Historical only. The matched quantum query budget omits uncomputation. Use analysis/qrom.py.",
        "reject_seed_term": reject,
        "correctness_term": correctness,
        "ideal_cpa_input": epsilon_cpa,
        "seed_collision_error": queries.seed_collision_error,
        "seed_o2h_error": queries.seed_o2h_error,
        "seed_error": queries.seed_error,
        "wire_cpa_input": wire_cpa,
        "ow_cpa_input": ow_cpa,
        "ow_convention": "Direct-message equality; no PCO correctness term is added.",
        "ow_cpa_term": ow_term,
        "bound": summary(reject + correctness + ow_term),
    }


def rom_bound(delta: float, epsilon_cpa: float, queries: Queries) -> dict[str, object]:
    result = qrom_bound(delta, epsilon_cpa, queries)
    result["formula_status"] = "Historical classical specialization only. See docs/qrom.md.",
    return result


def evaluate(delta_log2: float, epsilon_cpa_log2: float, queries: Queries) -> dict[str, object]:
    delta = 2.0**delta_log2
    epsilon_cpa = 2.0**epsilon_cpa_log2
    if not 0 <= delta <= 1:
        raise ValueError("delta must be a probability")
    if not 0 <= epsilon_cpa <= 0.5:
        raise ValueError("IND-CPA advantage under the half-centered convention must be in [0, 0.5]")
    return {
        "delta_log2": delta_log2,
        "epsilon_cpa_log2": epsilon_cpa_log2,
        "query_inputs": asdict(queries),
        "total_queries": {
            "Q_G": queries.total_g,
            "Q_H": queries.total_h,
            "Q_J": queries.total_j,
            "Q_rs": queries.total_rs,
            "Q_X": queries.total_x,
        },
        "rom_bound": rom_bound(delta, epsilon_cpa, queries),
        "qrom_bound": qrom_bound(delta, epsilon_cpa, queries),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--delta-log2", type=float, default=D_ENV_LOG2)
    parser.add_argument("--epsilon-cpa-log2", type=float, default=-1.0)
    for name in ("q-g", "q-h", "q-j", "q-d", "q-rs", "q-x"):
        parser.add_argument("--" + name, type=int, default=0)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not __package__:
        sys.path[:0] = [str(ROOT), str(ROOT / "src")]
    from analysis.correctness import verify
    cert = verify(ROOT / "analysis/results/correctness-v04.json")
    if cert["strict_bound"] != f"2^{D_ENV_LOG2:g}":
        raise ValueError("correctness bound does not match the replayed certificate")
    queries = Queries(args.q_g, args.q_h, args.q_j, args.q_d, args.q_rs, args.q_x)
    conditional_queries = Queries()
    document = {
        "status": "Archived calculation only. The original query totals do not cover coherent uncomputation. See docs/qrom.md.",
        "scope": "Local technical assessment only; not an independent production audit.",
        "advantage_convention": "absolute Pr[win]-1/2; bounds at or above 0.5 are vacuous",
        "selector_correctness": {
            "log2": D_ENV_LOG2,
            "meaning": "Ideal-sampling upper bound on E_key[max_message Pr_randomness[decryption_failure]].",
            "certificate": "analysis/results/correctness-v04.json",
            "certificate_replayed": True,
            "historical_norm_envelope_log2": NORM_ENVELOPE_LOG2,
            "established": True,
        },
        "fixed_message_reference": {
            "log2": FIXED_MESSAGE_DFR_LOG2,
            "meaning": "Historical fixed-message reference only; not the FO correctness input.",
        },
        "current_verified": {
            "assumptions": "Only the trivial epsilon_CPA<=1/2 is used for a numerical conclusion; MLWE and seed-query inputs must be supplied for any conditional evaluation.",
            "evaluation": evaluate(D_ENV_LOG2, -1.0, queries),
            "trivial_advantage_cap": 0.5,
        },
        "conditional_example": {
            "assumptions": "Hypothetical ideal epsilon_CPA=2^-128 with zero explicit queries; implicit KeyGen, challenge, and matched-simulation XOF budgets are included. The v0.4 correctness input uses the ideal-sampling certificate. No concrete CPA or CCA security level is established.",
            "evaluation": evaluate(D_ENV_LOG2, -128.0, conditional_queries),
        },
        "reproduction": "See docs/ind-cca.md for the historical calculation. Use analysis/qrom.py for the current theorem.",
    }
    text = json.dumps(document, indent=2, ensure_ascii=False, allow_nan=False) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text, encoding="utf-8")
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
