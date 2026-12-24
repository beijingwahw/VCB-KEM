from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from vcb_kem.codec import compress, decompress
from vcb_kem.params import GRAY_VALUES, LAYERS, PAM_LEVELS, Q

SOURCE_COMMIT = "75c26949a902ca297b181375bfb7cfaf22cce784"
Distribution = dict[int, float]


def centered_binomial(eta: int = 2) -> Distribution:
    return {
        value: math.comb(2 * eta, value + eta) / 2 ** (2 * eta)
        for value in range(-eta, eta + 1)
    }


def centered(value: int) -> int:
    residue = value % Q
    return residue if residue <= Q // 2 else residue - Q


def compression_error_law(width: int) -> Distribution:
    law: Distribution = {}
    for value in range(Q):
        error = centered(value - decompress(compress(value, width), width))
        law[error] = law.get(error, 0.0) + 1.0 / Q
    return law


def negate(law: Distribution) -> Distribution:
    return {-value: probability for value, probability in law.items()}


def clean(law: Distribution, threshold: float, stats: dict[str, float | int]) -> Distribution:
    retained = {}
    dropped = 0.0
    for value, probability in law.items():
        if probability > threshold:
            retained[value] = probability
        else:
            dropped += probability
    stats["pruned_mass"] += dropped
    stats["pruning_events"] += 1
    return retained


def convolve(left: Distribution, right: Distribution) -> Distribution:
    output: Distribution = {}
    for a, pa in left.items():
        for b, pb in right.items():
            value = a + b
            output[value] = output.get(value, 0.0) + pa * pb
    return output


def product(left: Distribution, right: Distribution) -> Distribution:
    output: Distribution = {}
    for a, pa in left.items():
        for b, pb in right.items():
            value = a * b
            output[value] = output.get(value, 0.0) + pa * pb
    return output


def iter_convolution(law: Distribution, count: int, threshold: float, stats: dict[str, float | int]) -> Distribution:
    if count < 1:
        raise ValueError("convolution count must be positive")
    result = {0: 1.0}
    for bit in bin(count)[2:]:
        result = clean(convolve(result, result), threshold, stats)
        if bit == "1":
            result = clean(convolve(result, law), threshold, stats)
    return result


def final_noise_law(k: int, du: int, dv: int, prune_log2: float = 300, eta: int = 2) -> tuple[Distribution, dict[str, float | int]]:
    stats: dict[str, float | int] = {"pruned_mass": 0.0, "pruning_events": 0}
    threshold = 2.0 ** (-prune_log2)
    chi = centered_binomial(eta)
    first_product = product(chi, chi)
    second_product = product(chi, convolve(chi, negate(compression_error_law(du))))
    first = iter_convolution(first_product, k * 256, threshold, stats)
    second = iter_convolution(second_product, k * 256, threshold, stats)
    combined = clean(convolve(first, second), threshold, stats)
    final = clean(convolve(combined, convolve(chi, negate(compression_error_law(dv)))), threshold, stats)
    stats["support"] = len(final)
    stats["retained_mass"] = sum(final.values())
    return final, stats


def moments(law: Distribution) -> tuple[float, float]:
    mean = sum(value * probability for value, probability in law.items())
    variance = sum((value - mean) ** 2 * probability for value, probability in law.items())
    return mean, variance


def binary_tail(law: Distribution) -> float:
    threshold = math.ceil(Q / 4)
    return sum(probability for value, probability in law.items() if abs(value) >= threshold)


def error_weight_laws(law: Distribution) -> list[dict[int, float]]:
    output = []
    for sent in range(8):
        weights = {weight: 0.0 for weight in range(4)}
        sent_gray = GRAY_VALUES[sent]
        for noise, probability in law.items():
            received_value = (PAM_LEVELS[sent] + noise) % Q
            received = min(
                range(8),
                key=lambda candidate: (
                    min(
                        (received_value - PAM_LEVELS[candidate]) % Q,
                        (PAM_LEVELS[candidate] - received_value) % Q,
                    ),
                    candidate,
                ),
            )
            weight = (sent_gray ^ GRAY_VALUES[received]).bit_count()
            weights[weight] += probability
        output.append(weights)
    return output


def raw_bit_probabilities(law: Distribution) -> dict[str, object]:
    per_symbol = []
    maximum = 0.0
    total = 0.0
    for sent in range(8):
        planes = []
        for bit in range(3):
            probability = 0.0
            for noise, chance in law.items():
                value = (PAM_LEVELS[sent] + noise) % Q
                received = min(
                    range(8),
                    key=lambda candidate: (
                        min((value - PAM_LEVELS[candidate]) % Q, (PAM_LEVELS[candidate] - value) % Q),
                        candidate,
                    ),
                )
                if ((GRAY_VALUES[sent] ^ GRAY_VALUES[received]) >> bit) & 1:
                    probability += chance
            planes.append(probability)
            maximum = max(maximum, probability)
        total += sum(planes) / 3
        per_symbol.append(planes)
    return {"average": total / 24, "maximum": maximum, "per_symbol_planes": per_symbol}


def model_dfr(weights: list[dict[int, float]]) -> dict[str, float]:
    if all(law[0] == 1.0 for law in weights):
        return {"log2": -math.inf, "theta": 0.0}

    def objective(theta: float) -> float:
        largest = max(
            sum(probability * math.exp(theta * weight) for weight, probability in law.items())
            for law in weights
        )
        return math.log(2) - 17 * theta + LAYERS * math.log(largest)

    left, right = 0.0, 64.0
    ratio = (math.sqrt(5) - 1) / 2
    x1 = right - ratio * (right - left)
    x2 = left + ratio * (right - left)
    f1, f2 = objective(x1), objective(x2)
    for _ in range(160):
        if f1 < f2:
            right, x2, f2 = x2, x1, f1
            x1 = right - ratio * (right - left)
            f1 = objective(x1)
        else:
            left, x1, f1 = x1, x2, f2
            x2 = left + ratio * (right - left)
            f2 = objective(x2)
    theta = (left + right) / 2
    log_bound = objective(theta)
    return {"log2": log_bound / math.log(2), "theta": theta}


def markov_dfr(weights: list[dict[int, float]]) -> float:
    largest_mean = max(
        sum(weight * probability for weight, probability in law.items())
        for law in weights
    )
    bound = 2 * LAYERS * largest_mean / 17
    return math.log2(bound) if bound else -math.inf


def shared_noise_fourth_moment_gap() -> float:
    chi = centered_binomial()
    second = sum(value * value * probability for value, probability in chi.items())
    fourth = sum(value ** 4 * probability for value, probability in chi.items())
    return 2 * (fourth - second ** 2) * second ** 2


def analyze(k: int, du: int, dv: int, prune_log2: float, eta: int = 2) -> dict[str, object]:
    started = time.perf_counter()
    law, stats = final_noise_law(k, du, dv, prune_log2, eta)
    mean, variance = moments(law)
    result: dict[str, object] = {
        "k": k,
        "du": du,
        "dv": dv,
        "eta": eta,
        "mean": mean,
        "variance": variance,
        "stats": stats,
        "elapsed_seconds": time.perf_counter() - started,
    }
    tail = binary_tail(law)
    result["binary_single_coefficient_tail"] = tail
    result["binary_256_union_log2"] = math.log2(256 * tail) if tail else -math.inf
    if (k, du, dv) in ((4, 10, 6), (4, 11, 8)):
        weights = error_weight_laws(law)
        result["raw_bit_probabilities"] = raw_bit_probabilities(law)
        result["per_symbol_weight_laws"] = [
            {str(weight): probability for weight, probability in law.items()}
            for law in weights
        ]
        result["independent_layer_model_dfr"] = model_dfr(weights)
        result["no_independence_markov_log2"] = markov_dfr(weights)
    return result


def json_safe(value):
    if isinstance(value, float) and not math.isfinite(value):
        return str(value)
    if isinstance(value, dict):
        return {key: json_safe(item) for key, item in value.items()}
    if isinstance(value, list):
        return [json_safe(item) for item in value]
    return value


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--prune-log2", type=float, default=300)
    parser.add_argument("--eta", type=int, default=1)
    parser.add_argument("--du", type=int, default=11)
    parser.add_argument("--dv", type=int, default=8)
    parser.add_argument("--output", type=Path, default=ROOT / "analysis" / "results" / "dfr.json")
    args = parser.parse_args()
    document = {
        "status": "numerical model estimates, not a security proof or strict unconditional DFR bound",
        "source": {
            "repository": "https://github.com/pq-crystals/security-estimates",
            "commit": SOURCE_COMMIT,
            "adaptations": "project rounding, tracked pruning, full tails, Gray/8-PAM joint error weights",
        },
        "prune_log2": args.prune_log2,
        "shared_noise_fourth_moment_gap": shared_noise_fourth_moment_gap(),
        "ml_kem_1024_baseline": analyze(4, 11, 5, args.prune_log2),
        "vcb_1024": analyze(4, args.du, args.dv, args.prune_log2, args.eta),
        "independence_warning": "The VCB model Chernoff bound assumes independent layer noise. Shared ephemeral r/e1 invalidates automatic unconditional independence. The Markov bound avoids that assumption but is loose.",
    }
    serialized = json_safe(document)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(serialized, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    print(json.dumps(serialized, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
