"""Shared fixtures and statistics for local timing diagnostics.

The timing scripts intentionally share this small module so that fixture
identity, round scheduling, record serialization and statistical accounting
remain consistent.  The measurements are diagnostic evidence and are not a
constant-time proof.
"""

from __future__ import annotations

from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from functools import partial
import hashlib
import json
import math
from pathlib import Path
import random
import statistics
import time
from typing import Callable, Iterable, Sequence

ROOT = Path(__file__).resolve().parent.parent
CSV_PATH = ROOT / "analysis" / "results" / "side-channel.csv"
JSON_PATH = ROOT / "analysis" / "results" / "side-channel.json"

DEFAULT_ITERATIONS = 128
DEFAULT_PERMUTATIONS = 4000
DEFAULT_BOOTSTRAP_RESAMPLES = 2000
DEFAULT_SCHEDULE_SEED = 0x56CB_0204
DEFAULT_PERMUTATION_SEED = 0x56CB_0205

KEM_CATEGORIES = (
    "valid", "random-invalid", "tampered-u", "tampered-v",
    "valid-zero", "valid-ones", "valid-pattern",
)
MICRO_CATEGORIES = ("BCH0", "BCH1", "BCH16", "BCH17")
RELEASE_BCH_WEIGHTS = (0, 1, 15, 16, 17)
RELEASE_MIXED_WEIGHT_PAIRS = ((1, 15), (1, 16))
RELEASE_CORPUS_SCHEMA = "vcb-kem-release-timing-corpus-v1"


@dataclass(frozen=True)
class TimingRecord:
    measurement: str
    category: str
    block: int | None
    round: int
    order: int
    sequence: int
    elapsed_ns: int
    semantic_check: str
    output_ok: bool
    output_sha256: str
    expected_sha256: str
    operation_id: str
    elapsed_cycles: int | None = None
    corpus_id: str | None = None
    key_id: str | None = None
    fixture_id: str | None = None
    round_id: str | None = None
    block_id: str | None = None
    stratum_id: str | None = None


@dataclass(frozen=True)
class TimedOperation:
    measurement: str
    category: str
    block: int | None
    function: Callable[[], object]
    expected: object
    semantic: str
    operation_id: str | None = None
    corpus_id: str | None = None
    key_id: str | None = None
    fixture_id: str | None = None
    round_id: str | None = None
    stratum_id: str | None = None


@dataclass(frozen=True)
class DecapsulationFixture:
    category: str
    fixture_id: str
    ciphertext: bytes
    expected: bytes


@dataclass(frozen=True)
class BCHFixture:
    fixture_id: str
    weights: tuple[int, int]
    blocks: tuple[tuple[tuple[int, ...], tuple[bytes, bool]], ...]


@dataclass
class Evaluation:
    d: bytes
    z: bytes
    ek: bytes
    dk: bytes
    message: bytes
    valid_ciphertext: bytes
    valid_shared_key: bytes
    decaps_fixtures: tuple[DecapsulationFixture, ...] = ()
    bch_fixtures: tuple[BCHFixture, ...] = ()
    setup_seconds: float = 0.0


@dataclass(frozen=True)
class ReleaseEntry:
    key_id: str
    message_id: str
    evaluation: Evaluation | object
    decaps_fixtures: tuple[DecapsulationFixture, ...] = ()
    controlled_fixtures: tuple[BCHFixture, ...] = ()


@dataclass(frozen=True)
class ReleaseCorpus:
    corpus_id: str
    seed: int
    entries: tuple[ReleaseEntry, ...]
    setup_seconds: float = 0.0
    schema: str = RELEASE_CORPUS_SCHEMA


def _digest(value: object) -> str:
    digest = hashlib.sha256()

    def update(item: object) -> None:
        if isinstance(item, bytes):
            digest.update(b"bytes" + len(item).to_bytes(8, "little") + item)
        elif isinstance(item, (tuple, list)):
            digest.update(b"sequence" + len(item).to_bytes(4, "little"))
            for element in item:
                update(element)
        elif isinstance(item, bool):
            digest.update(b"bool" + str(item).encode("ascii"))
        elif isinstance(item, int):
            digest.update(b"int" + str(item).encode("ascii"))
        else:
            raise TypeError(f"unsupported timed output type: {type(item).__name__}")

    update(value)
    return digest.hexdigest()


def _record_for_operation(
    operation: TimedOperation,
    round_index: int,
    order_index: int,
    sequence: int,
    elapsed_ns: int,
    output: object,
    output_ok: bool,
    elapsed_cycles: int | None = None,
) -> TimingRecord:
    fixture_id = operation.fixture_id or operation.operation_id or f"{operation.measurement}:{operation.category}"
    round_id = operation.round_id or (
        f"{operation.corpus_id}:round-{round_index:06d}" if operation.corpus_id else None
    )
    block_id = (
        f"{fixture_id}:block-{operation.block}"
        if operation.block is not None else None
    )
    return TimingRecord(
        measurement=operation.measurement,
        category=operation.category,
        block=operation.block,
        round=round_index,
        order=order_index,
        sequence=sequence,
        elapsed_ns=elapsed_ns,
        semantic_check=operation.semantic,
        output_ok=output_ok,
        output_sha256=_digest(output),
        expected_sha256=_digest(operation.expected),
        operation_id=operation.operation_id or f"{operation.measurement}:{fixture_id}",
        elapsed_cycles=elapsed_cycles,
        corpus_id=operation.corpus_id,
        key_id=operation.key_id,
        fixture_id=fixture_id,
        round_id=round_id,
        block_id=block_id,
        stratum_id=operation.stratum_id or (
            f"{operation.category}:block{operation.block}"
            if operation.block is not None else operation.category
        ),
    )


def _samples(
    records: Sequence[TimingRecord],
    measurement: str,
    category: str,
    block: int | None = None,
    metric: str = "elapsed_ns",
) -> list[float]:
    if metric not in ("elapsed_ns", "elapsed_cycles"):
        raise ValueError(f"unsupported timing metric: {metric}")
    result = []
    for record in records:
        if record.measurement != measurement or record.category != category:
            continue
        if block is not None and record.block != block:
            continue
        value = getattr(record, metric)
        if value is None:
            raise ValueError(f"record lacks {metric}")
        result.append(value)
    if not result:
        raise ValueError(f"no samples for {measurement}/{category}/{block}")
    return result


def describe(samples: Sequence[float]) -> dict[str, object]:
    values = list(samples)
    if not values:
        raise ValueError("cannot describe empty samples")
    ordered = sorted(values)
    def percentile(p: float) -> float:
        position = (len(ordered) - 1) * p
        low = math.floor(position)
        high = math.ceil(position)
        if low == high:
            return ordered[low]
        return ordered[low] + (ordered[high] - ordered[low]) * (position - low)
    return {
        "count": len(values),
        "mean": statistics.mean(values),
        "median": statistics.median(values),
        "stdev": statistics.stdev(values) if len(values) > 1 else 0.0,
        "min": min(values),
        "max": max(values),
        "p05": percentile(0.05),
        "p95": percentile(0.95),
    }


def _permutation_p_value(left: Sequence[float], right: Sequence[float], permutations: int, seed: int) -> float:
    # Cross multiply to preserve exact ties for integer timer readings.
    if not left or not right or permutations <= 0:
        raise ValueError("positive sample and permutation counts required")
    observed = abs(sum(right) * len(left) - sum(left) * len(right))
    total = sum(left) + sum(right)
    pooled = list(left) + list(right)
    left_count = len(left)
    rng = random.Random(seed)
    extreme = 0
    for _ in range(permutations):
        rng.shuffle(pooled)
        candidate = abs(total * left_count - sum(pooled[:left_count]) * len(pooled))
        extreme += int(candidate >= observed)
    return (extreme + 1) / (permutations + 1)


def _compare(
    baseline: str,
    other: str,
    left: Sequence[float],
    right: Sequence[float],
    permutations: int,
    seed: int,
    metric: str = "elapsed_ns",
) -> dict[str, object]:
    left_mean = statistics.mean(left)
    right_mean = statistics.mean(right)
    difference = right_mean - left_mean
    p_value = _permutation_p_value(left, right, permutations, seed)
    ordered = sorted(left)
    signed = sum(bisect_left(ordered, b) + bisect_right(ordered, b) - len(left) for b in right)
    variance = sum(statistics.variance(xs) / len(xs) for xs in (left, right) if len(xs) > 1)
    welch_t = difference / math.sqrt(variance) if variance and min(len(left), len(right)) >= 2 else None
    return {
        "baseline": baseline,
        "other": other,
        "metric": metric,
        "direction": {metric: "other-minus-baseline"},
        "difference": difference,
        "baseline_mean": left_mean,
        "other_mean": right_mean,
        "label_permutation": {
            "p_value": p_value,
            "permutations": permutations,
            "p_value_resolution": 1 / (permutations + 1),
        },
        "welch": {
            "difference": difference, "t": welch_t, "tail": "normal approximation",
            "p_value": None if welch_t is None else math.erfc(abs(welch_t) / math.sqrt(2)),
        },
        "rank_biserial_correlation": signed / (len(left) * len(right)),
    }


def _cluster_values(records: Sequence[TimingRecord], measurement: str, category: str, block: int | None, metric: str) -> dict[int, float]:
    grouped: dict[int, list[float]] = {}
    for record in records:
        if record.measurement == measurement and record.category == category and (block is None or record.block == block):
            value = getattr(record, metric)
            if value is None:
                raise ValueError(f"record lacks {metric}")
            grouped.setdefault(record.round, []).append(value)
    return {key: statistics.mean(value) for key, value in grouped.items()}


def compare_timing_records(
    records: Sequence[TimingRecord],
    measurement: str,
    baseline: str,
    other: str,
    permutations: int,
    seed: int,
    metric: str = "elapsed_ns",
    block: int | None = None,
    bootstrap_resamples: int = DEFAULT_BOOTSTRAP_RESAMPLES,
) -> dict[str, object]:
    left = _samples(records, measurement, baseline, block, metric)
    right = _samples(records, measurement, other, block, metric)
    result = _compare(baseline, other, left, right, permutations, seed, metric)
    left_rounds = _cluster_values(records, measurement, baseline, block, metric)
    right_rounds = _cluster_values(records, measurement, other, block, metric)
    if left_rounds.keys() != right_rounds.keys() or bootstrap_resamples < 1:
        raise ValueError("paired rounds and a positive bootstrap budget required")
    deltas = [right_rounds[i] - left_rounds[i] for i in sorted(left_rounds)]
    n = len(deltas)
    result["paired_round_cluster_count"] = n
    rng = random.Random(seed ^ 0x524F554E)
    observed = abs(math.fsum(deltas))
    extreme = sum(
        abs(math.fsum(x if rng.getrandbits(1) else -x for x in deltas)) >= observed
        for _ in range(permutations)
    )
    result["round_label_permutation"] = {
        "method": "paired round sign flips",
        "extreme": extreme,
        "p_value": (extreme + 1) / (permutations + 1),
        "permutations": permutations,
        "p_value_resolution": 1 / (permutations + 1),
    }
    rng = random.Random(seed ^ 0x424F4F54)
    means = sorted(math.fsum(rng.choices(deltas, k=n)) / n for _ in range(bootstrap_resamples))
    result["cluster_bootstrap"] = {
        "resamples": bootstrap_resamples,
        "mean_difference": math.fsum(deltas) / n,
        "method": "paired round means, nearest-rank percentiles",
        "ci95": [means[math.ceil(q * bootstrap_resamples) - 1] for q in (0.025, 0.975)],
    }
    return result


def apply_preregistered_holm(comparisons: dict[str, dict[str, object]], family: str):
    def probability(item):
        value = item["round_label_permutation"]["p_value"]
        if not 0 <= value <= 1:
            raise ValueError("invalid probability")
        return value

    ordered = sorted(comparisons.items(), key=lambda item: probability(item[1]))
    size = len(ordered)
    previous = 0.0
    for rank, (_, comparison) in enumerate(ordered, 1):
        p = probability(comparison)
        adjusted = min(1.0, max(previous, p * (size - rank + 1)))
        previous = adjusted
        comparison["holm"] = {"rank": rank, "adjusted_p_value": adjusted, "family": family}
    return comparisons, {"preregistered": True, "family": family, "family_size": size, "method": "Holm step-down"}


def synthetic_offset_positive_control(
    records: Sequence[TimingRecord], measurement: str, baseline: str, other: str,
    offset: float, permutations: int, seed: int, metric: str = "elapsed_ns",
    bootstrap_resamples: int = DEFAULT_BOOTSTRAP_RESAMPLES,
) -> dict[str, object]:
    left = _samples(records, measurement, baseline, metric=metric)
    right = _samples(records, measurement, other, metric=metric)
    before = statistics.mean(right) - statistics.mean(left)
    shifted = statistics.mean([x + offset for x in right]) - statistics.mean(left)
    recovered = shifted - before
    return {
        "synthetic": True,
        "recovered_offset": recovered,
        "included_in_measured_records": False,
        "offset": offset,
        "offset_recovered": offset > 0 and math.isclose(recovered, offset, abs_tol=1e-8),
        "baseline": baseline,
        "other": other,
        "metric": metric,
    }


def timing_input_accounting(records: Sequence[TimingRecord]) -> dict[str, object]:
    total = len(records)
    keys = {record.key_id for record in records if record.key_id is not None}
    fixtures = {record.fixture_id for record in records if record.fixture_id is not None}
    inputs = {
        (r.measurement, r.key_id, r.fixture_id or r.operation_id, r.block)
        for r in records
    }
    distinct = len(inputs)
    result = {
        "distinct_key_count": len(keys),
        "distinct_fixture_count": len(fixtures),
        "distinct_input_count": distinct,
        "repeated_measurement_count": max(0, total - distinct),
        "total_records": total,
        "repeated_measurements_are_independent_inputs": False,
    }
    return result


def _make_bch_fixture(message: bytes, weights: tuple[int, int], fixture_id: str) -> BCHFixture:
    from vcb_kem import bch

    blocks = []
    for index, weight in enumerate(weights):
        payload = message[index * 16:(index + 1) * 16]
        original = bch._encode_block_reference(payload)
        received = list(original)
        for position in range(weight):
            received[(position * 17 + index * 3) % len(received)] ^= 1
        if sum(a != b for a, b in zip(received, original)) != weight:
            raise ValueError("incorrect BCH fixture weight")
        expected = bch._decode_block_reference(received)
        if weight <= 16 and expected != (payload, True):
            raise ValueError("unexpected reference BCH output")
        blocks.append((tuple(received), expected))
    return BCHFixture(fixture_id, weights, tuple(blocks))


def _evaluation(d: bytes, z: bytes, message: bytes, prefix: str, release: bool) -> Evaluation:
    from vcb_kem import kem, randomness

    started = time.perf_counter()
    ek, dk = kem.keygen_deterministic(d, z)
    fixtures = []

    def add_valid(category, payload):
        ciphertext, shared = kem.encaps_deterministic(ek, payload)
        expected = randomness.derive_key(payload, ciphertext)
        if shared != expected:
            raise ValueError("encapsulated key disagrees with reference KDF")
        fixtures.append(DecapsulationFixture(category, f"{prefix}:{category}", ciphertext, expected))

    add_valid("valid", message)
    base = fixtures[0]
    ct = base.ciphertext
    invalid = [
        ("random-invalid", hashlib.shake_256(b"public-fixture" + message).digest(len(ct))),
        ("tampered-u", bytes([ct[0] ^ 1]) + ct[1:]),
        ("tampered-v", ct[:-1] + bytes([ct[-1] ^ 1])),
    ]
    if release:
        invalid.extend([
            ("tampered-u", bytes([ct[0] ^ 2]) + ct[1:]),
            ("tampered-v", ct[:-1] + bytes([ct[-1] ^ 2])),
        ])
    for index, (category, ciphertext) in enumerate(invalid):
        fixtures.append(DecapsulationFixture(
            category, f"{prefix}:{category}-{index}", ciphertext, randomness.implicit_reject(z, ciphertext)
        ))
    # These are public message boundaries. No decoder weight is inferred from a ciphertext.
    if release:
        for index in range(6):
            add_valid(f"valid-message-{index}", hashlib.sha256(message + bytes([index])).digest())
    else:
        add_valid("valid-zero", bytes(32))
        add_valid("valid-ones", bytes([255]) * 32)
        add_valid("valid-pattern", bytes([0x55, 0xaa]) * 16)
    if len({f.ciphertext for f in fixtures}) != len(fixtures):
        raise ValueError("duplicate decapsulation input")
    pairs = [(w, w) for w in RELEASE_BCH_WEIGHTS] + list(RELEASE_MIXED_WEIGHT_PAIRS)
    return Evaluation(
        d, z, ek, dk, message, ct, base.expected, tuple(fixtures),
        tuple(_make_bch_fixture(message, pair, f"{prefix}:bch-{pair[0]}-{pair[1]}") for pair in pairs),
        time.perf_counter() - started,
    )


def build_evaluation() -> Evaluation:
    vector = json.loads((ROOT / "tests/vectors/kem.json").read_bytes())
    evaluation = _evaluation(*(bytes.fromhex(vector[k]) for k in ("d", "z", "message")), "base", False)
    if (evaluation.valid_ciphertext.hex() != vector["ciphertext"]
            or evaluation.valid_shared_key.hex() != vector["shared_key"]
            or evaluation.decaps_fixtures[2].expected.hex() != vector["tamper"]["fallback_key"]):
        raise ValueError("fixture disagrees with project known answers")
    return evaluation


def _operations(evaluation: Evaluation) -> list[TimedOperation]:
    from vcb_kem import bch, kem

    operations = []
    for fixture in evaluation.bch_fixtures:
        category = f"BCH{fixture.weights[0]}"
        if category not in MICRO_CATEGORIES or fixture.weights[0] != fixture.weights[1]:
            continue
        for block, (received, expected) in enumerate(fixture.blocks):
            operations.append(TimedOperation(
                "decode_block", category, block, partial(bch.decode_block, received),
                expected, "reference BCH output", f"decode:{category}:{block}",
                fixture_id=fixture.fixture_id, stratum_id=f"{category}:block{block}",
            ))
    for fixture in evaluation.decaps_fixtures:
        operations.append(TimedOperation(
            "decaps", fixture.category, None, partial(kem.decaps, evaluation.dk, fixture.ciphertext),
            fixture.expected, "reference KDF or implicit rejection",
            f"decaps:{fixture.fixture_id}", key_id="base", fixture_id=fixture.fixture_id,
        ))
    return operations


def release_operation_counts(key_count: int, messages_per_key: int) -> dict[str, int]:
    per_entry_bch = 2 * (len(RELEASE_BCH_WEIGHTS) + len(RELEASE_MIXED_WEIGHT_PAIRS))
    per_entry_decaps = 12
    entries = key_count * messages_per_key
    return {
        "bch_per_entry": per_entry_bch,
        "decaps_per_entry": per_entry_decaps,
        "bch_per_round": entries * per_entry_bch,
        "decaps_per_round": entries * per_entry_decaps,
        "lifecycle_operations": 7,
    }


def release_operations(corpus: ReleaseCorpus) -> list[TimedOperation]:
    from vcb_kem import bch, kem

    operations = []
    for entry in corpus.entries:
        for fixture in entry.controlled_fixtures:
            for block, (received, expected) in enumerate(fixture.blocks):
                category = f"BCH{fixture.weights[block]}"
                operations.append(TimedOperation(
                    "decode_block", category, block, partial(bch.decode_block, received),
                    expected, "reference BCH output", f"decode:{fixture.fixture_id}:{block}",
                    corpus.corpus_id, entry.key_id, fixture.fixture_id,
                    stratum_id=f"{category}:block{block}",
                ))
        for fixture in entry.decaps_fixtures:
            operations.append(TimedOperation(
                "decaps", fixture.category, None, partial(kem.decaps, entry.evaluation.dk, fixture.ciphertext),
                fixture.expected, "reference KDF or implicit rejection", f"decaps:{fixture.fixture_id}",
                corpus.corpus_id, entry.key_id, fixture.fixture_id, stratum_id=fixture.category,
            ))
    return operations


def build_release_corpus(seed: int = 0x56CB_0204, key_count: int = 2, messages_per_key: int = 1) -> ReleaseCorpus:
    if key_count < 1 or messages_per_key < 1:
        raise ValueError("release corpus dimensions must be positive")
    started = time.perf_counter()
    entries = []
    for key_index in range(key_count):
        key_id = f"key-{key_index}"
        material = hashlib.shake_256(f"test:{seed}:{key_id}".encode()).digest(64)
        for message_index in range(messages_per_key):
            message_id = f"{key_id}:message-{message_index}"
            message = hashlib.sha256(f"test:{seed}:{message_id}".encode()).digest()
            ev = _evaluation(material[:32], material[32:], message, message_id, True)
            entries.append(ReleaseEntry(key_id, message_id, ev, ev.decaps_fixtures, ev.bch_fixtures))
    return ReleaseCorpus(
        corpus_id=f"corpus-{seed:08x}", seed=seed, entries=tuple(entries),
        setup_seconds=time.perf_counter() - started,
    )


def fixture_document(value: Evaluation | ReleaseCorpus) -> dict[str, object]:
    if isinstance(value, ReleaseCorpus):
        entries = value.entries
        return {
            "schema": RELEASE_CORPUS_SCHEMA,
            "corpus_id": value.corpus_id,
            "seed": value.seed,
            "key_count": len({entry.key_id for entry in entries}),
            "message_count": len(entries),
            "messages_per_key": len(entries) // len({entry.key_id for entry in entries}),
            "decaps_fixture_count_per_entry": len(entries[0].decaps_fixtures) if entries else 0,
            "bch_fixture_count_per_entry": len(entries[0].controlled_fixtures) if entries else 0,
        }
    return {
        "schema": "vcb-kem-timing-fixtures-v1",
        "message_sha256": hashlib.sha256(value.message).hexdigest(),
        "ciphertext_sha256": hashlib.sha256(value.valid_ciphertext).hexdigest(),
        "categories": list(KEM_CATEGORIES),
        "decaps_inputs": {f.category: _digest(f.ciphertext) for f in value.decaps_fixtures},
        "bch_inputs": {f.fixture_id: [_digest(word) for word, _ in f.blocks] for f in value.bch_fixtures},
        "reference_outputs": {op.operation_id: _digest(op.expected) for op in _operations(value)},
        "micro_categories": list(MICRO_CATEGORIES),
        "setup_seconds": value.setup_seconds,
    }


def _verify_baseline_source() -> None:
    # The historical benchmark is intentionally isolated from current native
    # sources.  A caller must provide a separately archived source tree.
    import os
    override = os.environ.get("VCB_SOURCE_ROOT")
    if not override or not Path(override).is_dir():
        raise RuntimeError("baseline source mismatch: historical source root is required")

