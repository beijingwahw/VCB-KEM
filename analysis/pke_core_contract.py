"""Replay PKE arithmetic models, public C/Python/Lean traces and a native KAT.

Call-site inventories are static. The --exhaustive mode also compiles extracted
C kernels and executes the Lean model. No production binary is instrumented.
"""

from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__" and not __package__:
    sys.path[:0] = [str(ROOT), str(ROOT / "src")]

from scripts.verify_qrom import PKE_THEOREMS, NTT_THEOREMS, BCH_THEOREMS, BCH_MODULES, PKE_EXTRA, QROM_EXTRA, MODULES, INCLUDED_SOURCES, STANDARD
from analysis import loop_lift, pke_lift

LEAN_THEOREMS = tuple(t for group in MODULES.values() for t in group)

PYTHON = ROOT / "src/vcb_kem/pke.py"
RING = ROOT / "src/vcb_kem/ring.py"
CODEC = ROOT / "src/vcb_kem/codec.py"
C_SOURCE = ROOT / "src/vcb_kem/_pke_native.c"
LEAN = ROOT / "formal/PKE.lean"
FORMAL = ROOT / "formal"
Q = 3329
N = 256
MU = 1290167
TWO32 = 1 << 32

def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def reduce_once(value: int) -> int:
    return value - Q * (1 if Q <= value else 0)


def barrett_reduce(value: int) -> int:
    quotient = (value * MU) // TWO32
    remainder = value - quotient * Q
    return remainder - Q * (1 if Q <= remainder else 0)


def c_mod_add(left: int, right: int) -> int:
    return reduce_once(left + right)


def c_mod_sub(left: int, right: int) -> int:
    return reduce_once(left + Q - right)


def py_compress(value: int, width: int) -> int:
    return (((value % Q) << width) + Q // 2) // Q % (1 << width)


def py_decompress(value: int, width: int) -> int:
    return (Q * value + (1 << (width - 1))) >> width


def pack12(x: int, y: int) -> tuple[int, int, int]:
    return (x & 0xFF, (x >> 8) | ((y & 0xF) << 4), y >> 4)


def unpack12(data: tuple[int, int, int]) -> tuple[int, int]:
    return (data[0] | ((data[1] & 0xF) << 8), (data[1] >> 4) | (data[2] << 4))


def _digest_ints(values) -> str:
    digest = hashlib.sha256()
    for value in values:
        digest.update(int(value).to_bytes(4, "little"))
    return digest.hexdigest()


def _exhaustive_certificate() -> dict[str, object]:
    reduce_values = list(range(2 * Q))
    reduce_out = [reduce_once(x) for x in reduce_values]
    if any(value != x % Q for x, value in zip(reduce_values, reduce_out)):
        raise AssertionError("reduce_once mismatch")

    add_count = Q * Q
    add_digest = _digest_ints(c_mod_add(left, right) for left in range(Q) for right in range(Q))
    sub_digest = _digest_ints(c_mod_sub(left, right) for left in range(Q) for right in range(Q))
    if any(c_mod_add(left, right) != (left + right) % Q for left in range(Q) for right in range(Q)):
        raise AssertionError("modular add mismatch")
    if any(c_mod_sub(left, right) != (left - right) % Q for left in range(Q) for right in range(Q)):
        raise AssertionError("modular subtract mismatch")

    compress_domains = {}
    for width in (8, 11):
        values = [py_compress(value, width) for value in range(Q)]
        if any(value >= 1 << width for value in values):
            raise AssertionError("compression range mismatch")
        compress_domains[str(width)] = {
            "inputs": Q,
            "digest": _digest_ints(values),
        }

    decompress_domains = {}
    for width in (8, 11):
        values = [py_decompress(value, width) for value in range(1 << width)]
        if any(value >= Q for value in values):
            raise AssertionError("decompression range mismatch")
        decompress_domains[str(width)] = {
            "inputs": 1 << width,
            "digest": _digest_ints(values),
        }

    pack_count = Q * Q
    pack_digest = _digest_ints(
        unpack12(pack12(x, y))[0] ^ (unpack12(pack12(x, y))[1] << 12)
        for x in range(Q) for y in range(Q)
    )
    if any(unpack12(pack12(x, y)) != (x, y) for x in range(Q) for y in range(Q)):
        raise AssertionError("radix-12 packing mismatch")

    barrett_count = (Q - 1) * (Q - 1) + 1
    barrett_digest = _digest_ints(barrett_reduce(value) for value in range(barrett_count))
    if any(barrett_reduce(value) != value % Q for value in range(barrett_count)):
        raise AssertionError("Barrett reduction mismatch")

    return {
        "reduce_once": {"inputs": len(reduce_values), "digest": _digest_ints(reduce_out)},
        "modular_add": {"inputs": add_count, "digest": add_digest},
        "modular_subtract": {"inputs": add_count, "digest": sub_digest},
        "compress": compress_domains,
        "decompress": decompress_domains,
        "pack12_roundtrip": {"pairs": pack_count, "digest": pack_digest},
        "barrett_reduce": {"inputs": barrett_count, "digest": barrett_digest},
    }


def _source_trace() -> dict[str, list[str]]:
    text = C_SOURCE.read_text(encoding="utf-8")
    expected = {
        "generate_key_core": (
            "hash_h", "hash_h", "sample_matrix", "matrix_ntt", "sample_poly",
            "sample_poly", "vector_ntt", "matrix_vector", "poly_add", "pack_poly12",
            "pack_poly12", "secure_zero",
        ),
        "encrypt_core": (
            "message_levels", "sample_matrix", "matrix_ntt", "sample_poly", "sample_poly",
            "vector_ntt", "matrix_vector", "poly_add", "compress", "pack11",
            "unpack_poly12", "dot_prefix", "sample_poly", "modular_add", "compress",
        ),
        "decrypt_core": (
            "unpack11", "decompress", "unpack_poly12", "dot_prefix", "decompress",
            "modular_subtract", "demodulate_block", "decode_validated", "ct_select8",
        ),
    }
    traces = {}
    for function, calls in expected.items():
        match = re.search(rf"static void {function}\([^{{]+\)\n\{{(?P<body>.*?)\n\}}", text, re.S)
        if match is None:
            raise ValueError(f"missing C function {function}")
        body = match.group("body")
        found = re.findall(r"\b([A-Za-z_]\w*)\s*\(", re.sub(r"/\*.*?\*/|//[^\n]*", "", body, flags=re.S))
        cursor = 0
        for call in calls:
            try:
                cursor = found.index(call, cursor) + 1
            except ValueError as exc:
                raise ValueError(f"missing call to {call} in {function}") from exc
        traces[function] = list(calls)
    return traces


def _python_trace() -> dict[str, list[str]]:
    tree = ast.parse(PYTHON.read_text(encoding="utf-8"), filename=str(PYTHON))
    traces = {}
    for name in ("_generate_key_reference", "_encrypt_reference", "_decrypt_reference"):
        function = next(node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name == name)
        calls = []
        for node in sorted((node for node in ast.walk(function) if isinstance(node, ast.Call)),
                           key=lambda item: (item.lineno, item.col_offset)):
            if isinstance(node.func, ast.Name):
                calls.append(node.func.id)
            elif isinstance(node.func, ast.Attribute):
                calls.append(node.func.attr)
        traces[name] = calls
    return traces


def _native_trace() -> dict[str, object]:
    from vcb_kem import pke
    vector = json.loads((ROOT / "tests" / "vectors" / "kem.json").read_text(encoding="utf-8"))
    d = bytes.fromhex(vector["d"])
    message = bytes.fromhex(vector["message"])
    coins = hashlib.sha3_256(b"pke-core-contract").digest()
    ek, secret = pke.generate_key(d)
    ciphertext = pke.encrypt(ek, message, coins)
    if (ek, secret) != pke._generate_key_reference(d):
        raise AssertionError("native key generation diverged from Python")
    if ciphertext != pke._encrypt_reference(ek, message, coins):
        raise AssertionError("native encryption diverged from Python")
    if pke.decrypt(secret, ciphertext) != message or pke._decrypt_reference(secret, ciphertext) != message:
        raise AssertionError("native decryption diverged from Python")
    return {
        "keygen": "native == Python reference",
        "encrypt": "native == Python reference",
        "decrypt": "native == Python reference",
        "ciphertext_sha256": hashlib.sha256(ciphertext).hexdigest(),
        "message_sha256": hashlib.sha256(message).hexdigest(),
    }


def _sources():
    paths = {
        "python_pke": PYTHON, "python_ring": RING, "python_codec": CODEC,
        "native_c": C_SOURCE, "lean": LEAN, "trace": ROOT / "analysis/pke_trace.py",
        "arithmetic_extractor": ROOT / "analysis/pke_lift.py",
        "loop_extractor": ROOT / "analysis/loop_lift.py",
        "bch_trace": ROOT / "analysis/bch_trace.py",
        "implementation_contract": ROOT / "analysis/implementation_contract.py",
        "xof_contract": ROOT / "analysis/xof_contract.py",
        "xof_bridge": ROOT / "analysis/xof_bridge.py",
        "mlwe_bound_certificate": ROOT / "analysis/mlwe_bound_certificate.py",
        "pke_qrom_interface": ROOT / "analysis/pke_qrom_interface.py",
        "bch_native": C_SOURCE.with_name("_bch_native.c"), "bch_python": PYTHON.with_name("bch.py"),
        "ntt_lean": LEAN.with_name("NTT.lean"), "bch_lean": LEAN.with_name("BCH.lean"),
        **{f"formal_{name[:-5]}": LEAN.with_name(name) for name in MODULES if name not in ("VCB.lean", "PKE.lean", "NTT.lean", "BCH.lean")},
        "lake": LEAN.with_name("lakefile.toml"), "toolchain": LEAN.with_name("lean-toolchain"),
        "matrix_lift": ROOT / "analysis/v5_sampler_lift.py",
        "fixed_sponge": ROOT / "analysis/v5_sponge_contract.py",
        "round_lift": ROOT / "analysis/v5_round_lift.py",
        "lane_extractor": ROOT / "analysis/v5_c_ops.py",
        "dynamic_matrix": ROOT / "analysis/v5_dynamic_contract.py",
        "game_runner": ROOT / "analysis/v5_game_contract.py",
        "key_codec_check": ROOT / "analysis/v5_key_codec.py",
        "contract": Path(__file__), "lean_verifier": ROOT / "scripts/verify_qrom.py",
        "timing_contract": ROOT / "analysis/results/side-channel-contract.json",
        "v5_path_contract": ROOT / "analysis/results/pure-public-v5-path-contract.json",
        "params": ROOT / "src/vcb_kem/params.py",
        "input": ROOT / "tests/vectors/kem.json",
    }
    return {key: {"path": path.relative_to(ROOT).as_posix(), "sha256": sha256(path)}
            for key, path in paths.items()}


def verify(*, exhaustive: bool = False) -> dict[str, object]:
    sources = _sources()
    proof = json.loads((ROOT / "analysis/results/qrom-lean.json").read_bytes())
    if proof.get("timing_contract_sha256") != sources["timing_contract"]["sha256"]:
        raise ValueError("stale timing contract, run scripts/verify_qrom.py first")
    if proof.get("v5_path_contract_sha256") != sources["v5_path_contract"]["sha256"]:
        raise ValueError("stale v0.5 path contract, run scripts/verify_qrom.py first")
    for path in FORMAL.glob("*.lean"):
        if proof.get("formal_sha256", {}).get(path.name) != sha256(path):
            raise ValueError(f"stale {path.name} proof, run scripts/verify_qrom.py first")
    for name in INCLUDED_SOURCES:
        path = ROOT / "src/vcb_kem" / name
        if proof.get("included_sha256", {}).get(name) != sha256(path):
            raise ValueError(f"stale {name} proof, run scripts/verify_qrom.py first")
    extraction = {**pke_lift.verify(), **loop_lift.verify()}
    if proof.get("source_extraction") != extraction:
        raise ValueError("missing or stale arithmetic extraction")
    for name in LEAN_THEOREMS:
        used = proof["checked_axioms"]["VCB." + name]
        if not isinstance(used, list) or not set(used) <= STANDARD:
            raise ValueError(f"unexpected axiom in {name}")
    from analysis import amd64_validation, v5_game_contract, v5_sampler_lift, v5_round_lift, v5_key_codec
    from analysis import native_kernels
    real_sampler = v5_game_contract.sampler_evidence()
    uniform = {"checked_axioms": {name: proof["checked_axioms"]["VCB." + name]
                                  for name in MODULES["V5Uniform.lean"]},
               "theorem": "VCB.QGame.Joint.V5.Loop.uniform_bound",
               "period_theorem": "VCB.QGame.Joint.V5.Loop.period_bound",
               "block_size_round": 1607, "state_bits": 1600}
    result = {
        "schema": "vcb-pke-core-semantics-v3",
        "amd64_validator": amd64_validation.contract(),
        "native_kernels": native_kernels.contract(),
        "matrix_source": v5_sampler_lift.verify(),
        "keccak_round": v5_round_lift.verify(),
        "fixed_sponge": proof["v5_game_replay"]["fixed_sponge"],
        "lane_trace": proof["v5_game_replay"]["lane_trace"],
        "real_sampler": real_sampler,
        "key_codec": v5_key_codec.verify_compiled() if exhaustive else v5_key_codec.contract(),
        "byte_api": proof["v5_game_replay"]["byte_api"],
        "uniform_sampler": uniform,
        "v5_game_replay_sha256": v5_game_contract.checked(proof, rerun=exhaustive),
        "constants": {"Q": Q, "N": N, "barrett_mu": MU, "DU": 11, "DV": 8},
        "sources": sources,
        "lean_theorems": list(LEAN_THEOREMS),
        "source_extraction": extraction,
        "c_source_call_subsequence": _source_trace(),
        "python_source_calls": _python_trace(),
        "native_trace": _native_trace(),
        "scope": {
            "key_decoding": "The native sticky word and Python bit accumulator refine the same canonical parser on all byte lists. Alignment, individual table values, unconsumed bytes and the exact read extent are checked. Source guards match fixed fragments and do not model preprocessing or interpreter semantics.",
            "binary": "The typed models agree on arbitrary byte lists with validation reported as success or failure. Uniform compact seeds and message tapes induce the program game. The ideal failure term factors conditionally on the complete ideal key. The compiled and Python codecs are checked in batches, not formally extracted.",
            "formal": "Scheduled NTT buffer product equals negacyclic convolution, pack11 roundtrip, both BCH decoder models recover any 128-bit payload at distance <= 16 on 252 bits, finite joint QROM table law and reference query quality, GF template and generic stack extraction, byte-addressed object-provenance memory and correction-buffer semantics, typed PKE wrapper with a finite native/Python/Lean key and ciphertext replay, 84+1 reference games, three XOF changes, separate SHA3 coins, ideal seed refresh, adaptive classical prefix, fixed Keccak sponge with all-seed matrix termination, arbitrary byte chunks, typed C Keccak stores and Python/C sampler loop semantics in the fixed conditional game",
            "remaining": "bounds for actual fixed sampling, MLWE, fixed hashes, practical resource limits and decryption errors, general C preprocessing, complete Python runtime semantics, compiler and whole-program equivalence",
        },
    }
    if exhaustive:
        from analysis.pke_trace import replay
        from analysis import bch_trace, side_channel_contract, v5_path_contract
        if side_channel_contract.checked_digest(replay=True) != proof["timing_contract_sha256"]:
            raise ValueError("timing evidence changed during replay")
        if v5_path_contract.checked_digest(replay=True) != proof["v5_path_contract_sha256"]:
            raise ValueError("v0.5 path evidence changed during replay")
        result["runtime_trace"] = replay()
        result["bch_trace"] = bch_trace.replay()
        result["python_formula_enumeration"] = _exhaustive_certificate()
    if sources != _sources():
        raise ValueError("source changed during replay")
    return result


def main() -> None:
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--exhaustive", action="store_true")
    parser.add_argument("--check", type=Path, help="compare the entire replay to an existing certificate")
    args = parser.parse_args()
    if args.check and args.output:
        parser.error("--check and --output are mutually exclusive")
    if args.output and not args.exhaustive:
        parser.error("--output requires --exhaustive")
    result = verify(exhaustive=args.exhaustive or args.check is not None)
    if args.check:
        if result != json.loads(args.check.read_bytes()):
            raise SystemExit("PKE replay differs from the saved certificate")
        print("PKE certificate replayed and matched")
        return
    text = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text, encoding="utf-8", newline="\n")
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
