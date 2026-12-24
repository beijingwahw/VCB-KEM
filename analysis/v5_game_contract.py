"""Cross-check the same public v0.5 inputs in native PKE, Python and Lean.

The Lean runner receives d, z, m and public SHA3/SHAKE preimages with domain and length.
No serialized key, polynomial or ciphertext is passed as an expected output.
Only deterministic public fixtures are used.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

from vcb_kem import pke, pure_public_v5 as v5
from analysis import real_sampler_crosscheck as sampler
from analysis import v5_dynamic_contract as dynamic, v5_sponge_contract as sponge, v5_c_ops

ROOT = Path(__file__).resolve().parents[1]
VECTOR = ROOT / "tests/vectors/kem.json"
V4 = b"VCB-KEM-1024/v0.4/"
V5 = b"VCB-KEM-1024/v0.5/"
CASES = ("honest", "changed", "zero")
MODULES = ("V5Wire.lean", "V5Experiment.lean", "V5Hybrids.lean", "V5Codec.lean",
           "V5Concrete.lean", "V5Replay.lean",
           "V5History.lean", "V5Dynamic.lean", "V5Refresh.lean", "V5Universal.lean",
           "V5Rejection.lean", "V5Seeded.lean", "V5End.lean",
           "V5Keccak.lean", "V5Sponge.lean", "V5Termination.lean", "V5Fixed.lean", "V5Cursor.lean",
           "V5CLanes.lean", "V5CBlock.lean", "V5ScanLoop.lean", "V5PythonLoop.lean", "V5LoopGame.lean",
           "V5Uniform.lean", "V5Packed.lean", "V5Adaptive.lean", "V5ConcreteClosure.lean",
           "V5Binary.lean", "V5ByteAPI.lean", "V5ByteGame.lean", "V5RowFailure.lean",
           "V5Validation.lean", "V5KeyMemory.lean", "V5Accumulator.lean",
           "V5Slices.lean", "V5DecodedGame.lean", "V5KeySource.lean", "V5AMD64.lean", "V5Kernels.lean")
SAMPLER_REPORT = ROOT / "analysis/results/real-sampler-crosscheck.json"
SAMPLER_RUNNER = 'import V5Packed\n#eval VCB.QGame.Joint.V5.Loop.runSampler "real-input.txt" "sampler.bin"\n'
RUNNER = 'import V5KeySource\n#eval VCB.QGame.Joint.V5.runFixture "calls.txt" "hashes.bin" "outputs.bin" (VCB.QGame.Joint.V5.Loop.Binary.runDecoded "byte-api.bin")\n'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def bindings():
    paths = [Path(__file__), Path(dynamic.__file__), Path(sponge.__file__), Path(v5_c_ops.__file__),
             Path(sampler.__file__), sampler.INPUT, SAMPLER_REPORT, ROOT / "analysis/amd64_validation.py",
             ROOT / "analysis/native_kernels.py",
             ROOT / "analysis/v5_round_lift.py", ROOT / "analysis/v5_sampler_lift.py", ROOT / "analysis/pke_trace.py", VECTOR, ROOT / "scripts/verify_qrom.py"]
    paths += [ROOT / "formal" / name for name in MODULES]
    paths += [ROOT / "src/vcb_kem" / name for name in (
        "pke.py", "_pke_native.c", "_bch_native.c", "pure_public_v5.py",
        "randomness.py", "codec.py", "modulation.py", "bch.py", "ring.py", "params.py")]
    return {path.relative_to(ROOT).as_posix(): sha(path.read_bytes()) for path in paths}


def require(ok, label):
    if not ok:
        raise ValueError(f"v0.5 game replay mismatch: {label}")


def sampler_evidence():
    evidence = json.loads(SAMPLER_REPORT.read_bytes())
    targets = evidence["targets"]
    require(set(targets) == {"windows-msvc", "linux-gcc", "linux-clang"}, "sampler targets")
    require(evidence["all_targets_equal"] is True, "sampler agreement")
    expected = targets["windows-msvc"]
    require(evidence["schema"] == expected["schema"] == "vcb-real-fixed-shake-sampler-crosscheck-v1"
            and evidence["checker_sha256"] == expected["checker_sha256"] == sha(Path(sampler.__file__).read_bytes())
            and expected["input_sha256"] == sha(sampler.INPUT.read_bytes()), "sampler sources")
    require(all(row == dict(expected, target=name) for name, row in targets.items()),
            "sampler target records")
    require(evidence["common_record_sha256"] == expected["record_sha256"]
            and expected["seed_count"] == 4 and expected["matrix_positions"] == 64
            and expected["coefficients"] == 64 * 256 and expected["record_bytes"] == 64 * 257 * 2,
            "sampler record")
    return evidence


def check_sampler_bytes(raw, expected):
    require(len(raw) == expected["record_bytes"], "sampler length")
    counts = [int.from_bytes(raw[i:i+2], "little") for i in range(0, len(raw), 514)]
    require((min(counts), max(counts), sum(counts)) ==
            (expected["count_min"], expected["count_max"], expected["count_sum"]), "sampler stops")
    require(sha(raw) == expected["record_sha256"], "sampler bytes")


def fixture():
    vector = json.loads(VECTOR.read_bytes())
    d, z, m = bytes.fromhex(vector["d"]), bytes([64]) * 64, bytes.fromhex(vector["message"])
    seed = d + z
    table = {}

    def hashed(data):
        result = hashlib.sha3_256(data).digest()
        table[data] = result
        return result

    def stream(data, n):
        result = hashlib.shake_256(data).digest(n)
        table[data] = result
        return result

    def samples(label, seed, rows, cols, n=64):
        for i in range(rows):
            for j in range(cols):
                stream(V4 + b"X" + bytes([len(label)]) + label + seed + bytes([i, j]), n)

    rho = hashed(V4 + b"Hrho" + d)
    sigma = hashed(V4 + b"Hsigma" + d)
    samples(b"A", rho, 4, 4, 768)
    for label in (b"s", b"e"):
        samples(label, sigma, 84, 4)
    ek, dk = v5.expand_seed(seed)
    key, secret = pke._generate_key_reference(d)
    ek_hash = hashed(V5 + b"Hek" + key)
    require(ek == key and dk == secret + key + ek_hash + z, "key expansion")
    require(sha(ek) == vector["ek_sha256"] and ek.endswith(rho), "known public key")

    def encrypt(msg):
        coins = hashed(V4 + b"G" + ek_hash + msg)
        require(coins == pke.derive_coins(ek_hash, msg), "coins")
        for label in (b"r", b"e1"):
            samples(label, coins, 1, 4)
        samples(b"e2", coins, 84, 1)
        ct = pke._encrypt_reference(ek, msg, coins)
        require(ct == pke.encrypt(ek, msg, coins), "encryption")
        return ct, coins

    ct, coins = encrypt(m)
    first, shared = v5.encaps_deterministic(ek, m)
    require(ct == first and sha(ct) == "3ee554998e8c39d61aa034afcea03b776e6c8b43a1757ac3dc8da068ab9f615c",
            "known v0.5 ciphertext")
    fields = {"ek": ek, "secret": secret, "ek_hash": ek_hash, "coins": coins, "ct": ct}
    for name, wire in zip(CASES, (ct, bytes([ct[0] ^ 1]) + ct[1:], bytes(len(ct))), strict=True):
        recovered = pke._decrypt_reference(secret, wire)
        require(recovered == pke.decrypt(secret, wire), f"{name} decrypt")
        regenerated, _ = encrypt(recovered)
        good = stream(V5 + b"KDF" + recovered + wire, 32)
        bad = stream(V5 + b"J" + z + wire, 32)
        match = regenerated == wire
        require(match == (name == "honest"), f"{name} match")
        selected = good if match else bad
        if match:
            require(recovered == m and shared == selected, "encapsulated key")
        require(v5.decaps(dk, wire) == selected == v5.decaps_from_seed(seed, wire),
                f"{name} selected key")
        for field, value in (("message", recovered), ("regenerated", regenerated),
                             ("valid", good), ("reject", bad), ("selected", selected)):
            fields[f"{name}.{field}"] = value
    rows = [d, z, m]
    for frame, result in sorted(table.items()):
        rows.extend((frame, result))
    payload = "".join(" ".join(map(str, row)) + "\n" for row in rows).encode("ascii")
    return payload, fields


def compare(fields, output):
    offset = 0
    for name, expected in fields.items():
        end = offset + len(expected)
        require(output[offset:end] == expected, f"Lean {name}")
        offset = end
    require(offset == len(output), "trailing Lean output")


def byte_fields(payload, fields):
    """Independent raw wrapper output, in the order written by Binary.runBytes."""
    _, row, _ = payload.splitlines()[:3]
    z = bytes(map(int, row.split()))
    require(len(z) == 64, "rejection seed")
    dk = fields["secret"] + fields["ek"] + fields["ek_hash"] + z
    return {
        "public": fields["ek"], "private": dk, "ciphertext": fields["ct"],
        "encapsulated": fields["honest.selected"],
        **{name: fields[name + ".selected"] for name in CASES},
    }


def byte_evidence(payload, fields):
    parts = byte_fields(payload, fields)
    raw = b"".join(parts.values())
    require(len(raw) == 388936, "byte API output length")
    return {
        "schema": "vcb-v5-byte-api-v2",
        "record_bytes": len(raw),
        "record_sha256": sha(raw),
        "fields": {k: {"bytes": len(v), "sha256": sha(v)} for k, v in parts.items()},
        "invalid": ["noncanonical_public", "noncanonical_secret", "cached_hash",
                    "trailing_private", "short_seed", "trailing_ciphertext"],
        "table_readers": {
            "models": ["C.validate+unpack", "Python.accumulator"],
            "coefficients_per_table": 86016,
            "reencoded": ["public", "private"],
            "invalid": ["first_pair", "last_high_q", "short_vector", "secret_pair"],
        },
        "scope": "Input validation as success or failure. No exception, compiler or timing equivalence.",
    }


def rejected_inputs(payload, fields):
    parts = byte_fields(payload, fields)
    ek, dk, ct = parts["public"], parts["private"], parts["ciphertext"]
    d, z, m = [bytes(map(int, line.split())) for line in payload.splitlines()[:3]]
    off = len(fields["secret"]) + len(ek)
    bad_hash = dk[:off] + bytes([dk[off] ^ 1]) + dk[off+1:]
    noncanonical = bytes([255]) * 3
    attempts = (
        lambda: v5.encaps_deterministic(noncanonical + ek[3:], m),
        lambda: v5.decaps(noncanonical + dk[3:], ct),
        lambda: v5.decaps(bad_hash, ct),
        lambda: v5.decaps(dk + bytes(1), ct),
        lambda: v5.expand_seed((d + z)[1:]),
        lambda: v5.decaps(dk, ct + bytes(1)),
    )
    for label, attempt in zip(byte_evidence(payload, fields)["invalid"], attempts, strict=True):
        try:
            attempt()
        except ValueError:
            continue
        raise ValueError(f"v0.5 accepted malformed input: {label}")


def describe(payload, fields):
    rejected_inputs(payload, fields)
    return {
        "schema": "vcb-v5-game-replay-v7",
        "byte_api": byte_evidence(payload, fields),
        "real_sampler_sha256": sampler_evidence()["common_record_sha256"],
        "sampler_runner_sha256": sha(SAMPLER_RUNNER.encode()),
        "lane_trace": v5_c_ops.witness()[2],
        "fixed_sponge": sponge.prepare(payload)[2],
        "dynamic_matrix": dynamic.witness()[2],
        "sources": bindings(),
        "runner_sha256": sha(RUNNER.encode()),
        "input_sha256": sha(payload),
        "hash_frames": (payload.count(b"\n") - 3) // 2,
        "matrix_prefix_bytes": 768,
        "fields": {k: {"bytes": len(v), "sha256": sha(v)} for k, v in fields.items()},
        "output_sha256": sha(b"".join(fields.values())),
        "scope": "One public key seed, three inputs and four matrix seeds. Lean, extracted C and Python agree on each sampler stopping point and coefficient. No universal source or compiler equivalence.",
    }


def replay(directory, run, compiler):
    before = bindings()
    expected = sampler_evidence()["targets"]["windows-msvc"]
    require(sampler.run("local") == dict(expected, target="local"), "native sampler")
    (directory / "real-input.txt").write_bytes(sampler.INPUT.read_bytes())
    (directory / "RunSampler.lean").write_bytes(SAMPLER_RUNNER.encode())
    require(not run(directory, compiler, "-DwarningAsError=true", "RunSampler.lean"),
            "unexpected Lean sampler diagnostics")
    check_sampler_bytes((directory / "sampler.bin").read_bytes(), expected)
    lanes = v5_c_ops.replay(directory, run, compiler)
    matrix = dynamic.replay(directory, run, compiler)
    payload, fields = fixture()
    data, hashes, evidence = sponge.prepare(payload, native=True)
    (directory / "calls.txt").write_bytes(data)
    (directory / "RunFixture.lean").write_bytes(RUNNER.encode())
    result = run(directory, compiler, "-DwarningAsError=true", "RunFixture.lean")
    require(not result, "unexpected Lean diagnostics")
    require((directory / "hashes.bin").read_bytes() == hashes, "Lean fixed sponge")
    compare(fields, (directory / "outputs.bin").read_bytes())
    compare(byte_fields(payload, fields), (directory / "byte-api.bin").read_bytes())
    report = describe(payload, fields)
    require(lanes == report["lane_trace"], "Keccak store sequence")
    require(evidence == report["fixed_sponge"], "fixed sponge evidence")
    require(matrix == report["dynamic_matrix"], "dynamic matrix evidence")
    require(before == report["sources"], "source change")
    return report


def checked(report, *, rerun=False):
    record = report.get("v5_game_replay", {})
    require(record.get("schema") == "vcb-v5-game-replay-v7" and
            record.get("byte_api", {}).get("schema") == "vcb-v5-byte-api-v2" and
            "table_readers" in record["byte_api"], "byte API schema")
    require(record.get("sources") == bindings(), "stale source binding")
    require(record.get("runner_sha256") == sha(RUNNER.encode()), "runner")
    require(record.get("sampler_runner_sha256") == sha(SAMPLER_RUNNER.encode()), "sampler runner")
    require(record.get("real_sampler_sha256") == sampler_evidence()["common_record_sha256"],
            "real sampler")
    if rerun:
        require(record == describe(*fixture()), "runtime evidence")
    return sha(json.dumps(record, sort_keys=True, separators=(",", ":")).encode())
