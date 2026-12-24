"""Source-level contract for the pure-public v0.5 wrapper.

This is a deterministic audit artifact. It checks the Python AST call order,
native entry points, protocol constants and source hashes. It does not claim
that the PKE core is already formally verified.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__" and not __package__:
    import sys
    sys.path[:0] = [str(ROOT), str(ROOT / "src")]
from scripts.verify_qrom import MODULES, STANDARD
from analysis import amd64_validation, native_kernels
PYTHON = ROOT / "src/vcb_kem/pure_public_v5.py"
PKE_C = ROOT / "src/vcb_kem/_pke_native.c"
LEAN = ROOT / "formal/VCB.lean"
INTERFACE_LEAN = ROOT / "formal/PKEInterface.lean"
XOF_LEAN = ROOT / "formal/XOFContract.lean"
MLWE_LEAN = ROOT / "formal/MLWENumeric.lean"

EXPECTED_CONSTANTS = {
    "VERSION_DOMAIN": "VCB-KEM-1024/v0.5",
    "REJECT_SEED_BYTES": 64,
    "COMPACT_SEED_BYTES": 96,
    "CIPHERTEXT_SIZE": 1576,
    "SHARED_KEY_BYTES": 32,
}
EXPECTED_DECAPS = (
    "_validate_dk", "_validate_ciphertext", "compare_digest", "_key_hash",
    "decrypt", "derive_coins", "encrypt", "compare_digest", "_derive_key", "_reject",
    "select_key",
)
EXPECTED_LEAN_THEOREMS = (
    "v5_honest_roundtrip",
    "v5_reject_branch",
    "v5_failure_subset",
    "public_margin_10k",
    "adaptive_ind_cca_512",
    "public_adaptive_10k_64",
    "v5_contract_lengths",
    "resource_adaptive_v5",
    "resource_pure_public_10k_64",
)
EXPECTED_LEAN_CONSTANTS = {
    "v5RejectSeedBytes": 64,
    "v5CompactSeedBytes": 96,
    "v5CiphertextBytes": 1576,
    "v5SharedKeyBytes": 32,
}
EXPECTED_INTERFACE_THEOREMS = (
    "Interface.wrapper_encaps", "Interface.wrapper_decaps", "Interface.wrapper_roundtrip",
    "Interface.wrapper_failure_subset", "Interface.wrapper_reject", "Interface.byte_contract",
)
EXPECTED_INTERFACE_CONSTANTS = {
    "messageBytes": 32, "coinsBytes": 32, "ciphertextBytes": 1576,
    "sharedKeyBytes": 32, "rejectSeedBytes": 64,
}
EXPECTED_XOF_THEOREMS = (
    "XOF.domains_distinct", "XOF.output_contract", "XOF.fixed_bridge_bound",
    "XOF.fixed_bridge_ind_cca",
)
EXPECTED_MLWE_THEOREMS = (
    "MLWE.alphaWitness_nonneg", "MLWE.joint_gap", "MLWE.joint_margin",
    "MLWE.public_margin_numeric", "MLWE.public_adaptive_numeric",
)


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _calls(function: ast.FunctionDef) -> list[str]:
    result = []
    for node in ast.walk(function):
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Attribute):
                result.append((node.lineno, node.col_offset, node.func.attr))
            elif isinstance(node.func, ast.Name):
                result.append((node.lineno, node.col_offset, node.func.id))
    return [name for _, _, name in sorted(result)]


def _literal_assignments(tree: ast.Module) -> dict[str, object]:
    values = {}
    known = {}
    def evaluate(node):
        if isinstance(node, ast.Constant):
            return node.value
        if isinstance(node, ast.Name) and node.id in known:
            return known[node.id]
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
            return evaluate(node.left) + evaluate(node.right)
        raise ValueError
    for node in tree.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            try:
                values[node.targets[0].id] = evaluate(node.value)
                known[node.targets[0].id] = values[node.targets[0].id]
            except (ValueError, TypeError):
                continue
    return values


def _lean_contract(text: str) -> tuple[dict[str, int], list[str]]:
    constants = {}
    for name, expected in EXPECTED_LEAN_CONSTANTS.items():
        marker = f"def {name} : ℕ := "
        start = text.find(marker)
        if start < 0:
            raise ValueError(f"missing Lean contract constant {name}")
        value_start = start + len(marker)
        value = []
        while value_start < len(text) and text[value_start].isdigit():
            value.append(text[value_start])
            value_start += 1
        if not value or int("".join(value)) != expected:
            raise ValueError(f"Lean contract constant mismatch for {name}")
        constants[name] = int("".join(value))
    for theorem in EXPECTED_LEAN_THEOREMS:
        if f"theorem {theorem} " not in text:
            raise ValueError(f"missing Lean wrapper theorem {theorem}")
    return constants, list(EXPECTED_LEAN_THEOREMS)


def _checked_lean(report, names):
    if report["formal_sha256"].get(LEAN.name) != _sha256(LEAN):
        raise ValueError("stale wrapper proof, run scripts/verify_qrom.py first")
    checked = {}
    for name in names:
        used = report["checked_axioms"].get("VCB." + name)
        if not isinstance(used, list) or not set(used) <= STANDARD:
            raise ValueError(f"missing or untrusted wrapper theorem {name}")
        checked[name] = used
    return checked


def _checked_module(report, path: Path, names: tuple[str, ...]) -> dict[str, list[str]]:
    if report["formal_sha256"].get(path.name) != _sha256(path):
        raise ValueError(f"stale {path.name} proof, run scripts/verify_qrom.py first")
    return _checked_lean(report, names)


def _interface_contract(text: str) -> tuple[dict[str, int], list[str]]:
    constants = {}
    for name, expected in EXPECTED_INTERFACE_CONSTANTS.items():
        marker = f"def {name} : Nat := "
        start = text.find(marker)
        if start < 0:
            raise ValueError(f"missing interface constant {name}")
        pos = start + len(marker)
        digits = []
        while pos < len(text) and text[pos].isdigit():
            digits.append(text[pos])
            pos += 1
        if not digits or int("".join(digits)) != expected:
            raise ValueError(f"interface constant mismatch {name}")
        constants[name] = int("".join(digits))
    for theorem in EXPECTED_INTERFACE_THEOREMS:
        if f"theorem {theorem.split('.', 1)[1]} " not in text:
            raise ValueError(f"missing interface theorem {theorem}")
    return constants, list(EXPECTED_INTERFACE_THEOREMS)


def _path_statements(functions):
    # Compare syntax trees, including argument identities and return order.
    statements = {
        "expand_seed": ["return keygen_deterministic(seed[:32], seed[32:])"],
        "keygen_deterministic": [
            "ek, secret = pke.generate_key(d)",
            "dk = secret + ek + _key_hash(ek) + z",
            "return ek, dk",
        ],
        "encaps": ["return encaps_deterministic(ek, secrets.token_bytes(MESSAGE_BYTES))"],
        "encaps_deterministic": [
            "coins = pke.derive_coins(_key_hash(ek), message)",
            "ciphertext = pke.encrypt(ek, message, coins)",
            "shared_key = _derive_key(message, ciphertext)",
            "return ciphertext, shared_key",
        ],
        "decaps": [
            "secret = dk[:SECRET_BYTES]", "ek = dk[SECRET_BYTES:EK_HASH_OFFSET]",
            "ek_hash = dk[EK_HASH_OFFSET:EK_HASH_OFFSET + 32]", "z = dk[EK_HASH_OFFSET + 32:]",
            "message = pke.decrypt(secret, ciphertext)",
            "coins = pke.derive_coins(ek_hash, message)",
            "regenerated = pke.encrypt(ek, message, coins)",
            "match = int(hmac.compare_digest(regenerated, ciphertext))",
            "valid = _derive_key(message, ciphertext)", "reject = _reject(z, ciphertext)",
            "return pke.select_key(valid, reject, match)",
        ],
        "decaps_from_seed": ["_, dk = expand_seed(seed)", "return decaps(dk, ciphertext)"],
    }
    for name, expected in statements.items():
        actual = [node for node in functions[name].body if isinstance(node, (ast.Assign, ast.Return))]
        if [ast.dump(node) for node in actual] != [ast.dump(ast.parse(s).body[0]) for s in expected]:
            raise ValueError(f"v0.5 wrapper data flow mismatch in {name}")
    # Validate every branch leading to the decoder and the cached hash.
    # Error messages may change, exception classes and lengths may not.
    checks = {
        "_validate_dk": [("type(dk) is not bytes", "TypeError"),
                         ("len(dk) != DK_V5_SIZE", "ValueError")],
        "_validate_ciphertext": [("type(ciphertext) is not bytes", "TypeError"),
                                 ("len(ciphertext) != CIPHERTEXT_SIZE", "ValueError")],
        "_validate_seed": [("type(seed) is not bytes", "TypeError"),
                           ("len(seed) != REJECT_SEED_BYTES", "ValueError")],
        "expand_seed": [("type(seed) is not bytes", "TypeError"),
                        ("len(seed) != COMPACT_SEED_BYTES", "ValueError"), statements["expand_seed"][0]],
        "_key_hash": [("type(ek) is not bytes or len(ek) != EK_SIZE", "ValueError"),
                      'return hashlib.sha3_256(VERSION_DOMAIN + b"/H" + b"ek" + ek).digest()'],
        "_derive_key": ['pke._validate_seed(message, "message")', '_validate_ciphertext(ciphertext)',
                        'return hashlib.shake_256(VERSION_DOMAIN + b"/KDF" + message + ciphertext).digest(SHARED_KEY_BYTES)'],
        "_reject": ['_validate_seed(z, "z")', '_validate_ciphertext(ciphertext)',
                    'return hashlib.shake_256(VERSION_DOMAIN + b"/J" + z + ciphertext).digest(SHARED_KEY_BYTES)'],
        "keygen": ['return keygen_deterministic(secrets.token_bytes(32), secrets.token_bytes(REJECT_SEED_BYTES))'],
        "keygen_compact": ["seed = secrets.token_bytes(COMPACT_SEED_BYTES)",
                           "ek, _ = expand_seed(seed)", "return ek, seed"],
        "encaps": statements["encaps"],
        "keygen_deterministic": ['pke._validate_seed(d, "d")', '_validate_seed(z, "z")',
                                 *statements["keygen_deterministic"][:2],
                                 ("len(ek) != EK_SIZE or len(dk) != DK_V5_SIZE", "AssertionError"),
                                 "return ek, dk"],
        "encaps_deterministic": ['pke._validate_seed(message, "message")',
                                 *statements["encaps_deterministic"][:3],
                                 ("len(shared_key) != SHARED_KEY_BYTES", "AssertionError"),
                                 "return ciphertext, shared_key"],
        "decaps": ["_validate_dk(dk)", "_validate_ciphertext(ciphertext)",
                   *statements["decaps"][:4],
                   ("not hmac.compare_digest(ek_hash, _key_hash(ek))", "ValueError"),
                   *statements["decaps"][4:]],
        "decaps_from_seed": ["_validate_ciphertext(ciphertext)", *statements["decaps_from_seed"]],
    }
    for name, required in checks.items():
        body = functions[name].body
        if len(body) != len(required):
            raise ValueError(f"v0.5 validation sequence mismatch in {name}")
        for node, spec in zip(body, required, strict=True):
            if isinstance(spec, str):
                ok = ast.dump(node) == ast.dump(ast.parse(spec).body[0])
            else:
                expr, error = spec
                ok = (isinstance(node, ast.If) and not node.orelse and len(node.body) == 1
                      and ast.dump(node.test) == ast.dump(ast.parse(expr, mode="eval").body)
                      and isinstance(node.body[0], ast.Raise) and node.body[0].cause is None
                      and isinstance(node.body[0].exc, ast.Call)
                      and isinstance(node.body[0].exc.func, ast.Name) and node.body[0].exc.func.id == error)
            if not ok:
                raise ValueError(f"v0.5 validation mismatch in {name}")
    return statements


def _selector_check():
    from vcb_kem import pke
    tested = 0
    for a in range(256):
        left = bytes([a]) * 32
        for start in range(0, 256, 32):
            right = bytes(range(start, start + 32))
            for bit, expected in enumerate((right, left)):
                if pke.select_key(left, right, bit) != expected:
                    raise ValueError("native byte selection mismatch")
                tested += len(left)
    return tested


def _check_scenarios(mlwe, bridge, base):
    from analysis import mlwe_bound_certificate, xof_bridge, xof_contract
    a, b = Fraction(mlwe["alpha4"]), Fraction(mlwe["alpha88"])
    if ((a, b) != (Fraction(base["alpha4"]), Fraction(base["alpha88"]))
            or mlwe != mlwe_bound_certificate.certificate(a, b)
            or not mlwe["formal_theorem"] or not mlwe["margin_satisfied"]):
        raise ValueError("inconsistent conditional MLWE example")
    epsilon = Fraction(bridge["epsilon_xof"])
    fixed = json.loads((ROOT / "analysis/results/xof-contract.json").read_bytes())
    if bridge != xof_bridge.compose(epsilon) or fixed != xof_contract.verify(epsilon):
        raise ValueError("inconsistent conditional fixed-XOF example")


def verify(*, functional_only: bool = False) -> dict[str, object]:
    """Check program correspondence first. Legacy numeric examples are optional."""
    tree = ast.parse(PYTHON.read_text(encoding="utf-8"), filename=str(PYTHON))
    functions = {node.name: node for node in tree.body if isinstance(node, ast.FunctionDef)}
    if len(functions) != sum(isinstance(node, ast.FunctionDef) for node in tree.body):
        raise ValueError("duplicate wrapper function")
    required = {"expand_seed", "_key_hash", "_validate_seed", "_validate_ciphertext", "_validate_dk",
                "_derive_key", "_reject", "keygen", "keygen_compact", "keygen_deterministic", "encaps",
                "encaps_deterministic", "decaps", "decaps_from_seed", "check_keypair"}
    if not required <= functions.keys():
        raise ValueError("missing v0.5 wrapper functions")
    literals = _literal_assignments(tree)
    if literals.get("VERSION_DOMAIN") != EXPECTED_CONSTANTS["VERSION_DOMAIN"].encode():
        raise ValueError("wrong v0.5 domain")
    if literals.get("REJECT_SEED_BYTES") != 64:
        raise ValueError("wrong rejection seed size")
    if literals.get("COMPACT_SEED_BYTES") != 96:
        raise ValueError("wrong compact seed size")
    decap_calls = _calls(functions["decaps"])
    cursor = -1
    positions = []
    for call in EXPECTED_DECAPS:
        try:
            cursor = decap_calls.index(call, cursor + 1)
        except ValueError as error:
            raise ValueError(f"decapsulation call order missing {call}") from error
        positions.append(cursor)
    c_text = PKE_C.read_text(encoding="utf-8")
    entries = ("generate_key", "encrypt", "decrypt", "derive_coins", "select")
    for entry in entries:
        symbol = f"native_{entry}"
        if not re.search(rf'\{{"{entry}",\s*{symbol},\s*METH_', c_text):
            raise ValueError(f"native entry point missing {symbol}")
    lean_constants, lean_theorems = _lean_contract(LEAN.read_text(encoding="utf-8"))
    report = json.loads((ROOT / "analysis/results/qrom-lean.json").read_bytes())
    from analysis import v5_game_contract, v5_path_contract, v5_sampler_lift, v5_round_lift, v5_key_codec
    real_sampler = v5_game_contract.sampler_evidence()
    dependencies = _checked_lean(report, lean_theorems)
    interface_constants, interface_theorems = _interface_contract(
        INTERFACE_LEAN.read_text(encoding="utf-8")
    )
    interface_dependencies = _checked_module(report, INTERFACE_LEAN, EXPECTED_INTERFACE_THEOREMS)
    xof_dependencies = _checked_module(report, XOF_LEAN, EXPECTED_XOF_THEOREMS)
    from analysis import xof_contract
    from analysis import pke_qrom_interface
    xof = xof_contract.verify()
    pke_interface_witness = pke_qrom_interface.verify()
    stored_pke_interface = json.loads((ROOT / "analysis/results/pke-qrom-interface.json").read_bytes())
    if pke_interface_witness != stored_pke_interface:
        raise ValueError("stale PKE/QROM runtime interface witness")
    paths_digest = v5_path_contract.checked_digest()
    if paths_digest != report.get("v5_path_contract_sha256"):
        raise ValueError("v0.5 path replay and Lean report disagree")
    extra = {name: _checked_module(report, ROOT / "formal" / name, MODULES[name])
             for name in ("V5Paths.lean", "V5Composition.lean")}
    games = {name: _checked_module(report, ROOT / "formal" / name, MODULES[name])
             for name in v5_game_contract.MODULES}
    uniform = games["V5Uniform.lean"]
    replay_digest = v5_game_contract.checked(report, rerun=True)
    from vcb_kem import pure_public_v5 as v5
    for name, expected in EXPECTED_CONSTANTS.items():
        value = getattr(v5, name)
        if (value.decode("ascii") if isinstance(value, bytes) else value) != expected:
            raise ValueError(f"unexpected wrapper value for {name}")
    if (v5.SECRET_BYTES, v5.EK_SIZE, v5.EK_HASH_OFFSET, v5.DK_V5_SIZE) != (129024, 129056, 258080, 258176):
        raise ValueError("v0.5 serialized key layout mismatch")
    result = {
        "schema": "vcb-pure-public-v5-implementation-contract-v5",
        "public_paths": {"sha256": paths_digest, "checked_axioms": extra,
                         "assignment_and_return_statements": _path_statements(functions),
                         "native_selector_byte_cases": _selector_check()},
        "matrix_source": v5_sampler_lift.verify(),
        "keccak_round": v5_round_lift.verify(),
        "games": {"checked_axioms": games, "replay_sha256": replay_digest,
                  "reference_mass": "VCB.QGame.Joint.V5.reduced_mass",
                  "coin_row_loss": "8*q^2/2^256",
                  "prefix_loss": "pre/2^256 + fixedError",
                  "adaptive_route": {
                      "bound": "VCB.QGame.Joint.V5.Loop.programs_bound",
                      "functional": "VCB.QGame.Joint.V5.Loop.concrete_functional_closure",
                      "prefix_loss": "pre/2^256",
                      "failure": "tableCost",
                      "mlwe": "max 0 (stage 0 - last5)",
                      "fixed_functions": "jointGap",
                      "stages": ["prefixIdeal", "sampling", "setValid", "setReject", "install"],
                      "comparison": "min total5 (jointGap + idealBudget)",
                  },
                  "dynamic_matrix": report["v5_game_replay"]["dynamic_matrix"],
                  "fixed_sponge": report["v5_game_replay"]["fixed_sponge"],
                  "lane_trace": report["v5_game_replay"]["lane_trace"],
                  "real_sampler": real_sampler,
                  "byte_api": report["v5_game_replay"]["byte_api"],
                  "key_codec": v5_key_codec.contract(),
                  "uniform_sampler": {"checked_axioms": uniform,
                                      "theorem": "VCB.QGame.Joint.V5.Loop.uniform_bound",
                                      "period_theorem": "VCB.QGame.Joint.V5.Loop.period_bound",
                                      "block_size_round": 1607,
                                      "state_bits": 1600},
                  "mlwe": {"columns": 84, "shared_ephemeral_rows": 88, "joint_steps": 1},
                  "shake_games": ["labelGame", "sampled", "valid", "fixed"],
                  "sha3_coins_game": "concrete"},
        "security_obligations": {
            "theorem": "VCB.QGame.Joint.V5.Loop.loop_bound",
            "byte_model": "VCB.QGame.Joint.V5.Loop.Binary.all_inputs",
            "byte_game": "VCB.QGame.Joint.V5.Loop.Binary.byte_game_eq",
            "byte_bound": "VCB.QGame.Joint.V5.Loop.Binary.byte_bound",
            "ideal_failure": "VCB.QGame.Joint.V5.Loop.Binary.table_exact",
            "byte_row_bound": "VCB.QGame.Joint.V5.Loop.Binary.row_bound",
            "decoder_equivalence": "VCB.QGame.Joint.V5.Loop.Binary.decoder_equivalence",
            "reader_equivalence": "VCB.QGame.Joint.V5.Loop.Binary.independent_reads",
            "reader_extent": "VCB.QGame.Joint.V5.Loop.Binary.loads_iff",
            "reader_fragments": "VCB.QGame.Joint.V5.Loop.Binary.extract_reader_sound",
            "decoded_game": "VCB.QGame.Joint.V5.Loop.Binary.decoded_game",
            "decoded_bound": "VCB.QGame.Joint.V5.Loop.Binary.decoded_bound",
            "decoded_margin": "VCB.QGame.Joint.V5.Loop.Binary.decoded_margin",
            "decoded_conditional64": "VCB.QGame.Joint.V5.Loop.Binary.decoded_conditional64",
            "amd64_validator": amd64_validation.contract(),
            "native_kernels": native_kernels.contract(),
            "conditional_scope": {
                "status": "sufficient-conditions-only",
                "numeric_premises_proved": False,
                "pre_max": 2**12, "query_max": 2**26,
                "column_and_terminal_max": "2^-256",
                "each_prefix_change_max": "2^-67",
                "ideal_error_max": "2^-342",
                "conditional_advantage_lt": "2^-64",
            },
            "program_bound": "VCB.QGame.Joint.V5.Loop.programs_bound",
            "functional_closure": "VCB.QGame.Joint.V5.Loop.concrete_functional_closure",
            "fixed_instance": "VCB.QGame.Joint.V5.fixed_bound",
            "machine": "Typed C word stores, prefix buffers and Python sampler loop. Template matching, runtime, allocation and compilation remain trusted.",
            "seed": "Typed independent ideal tables and shared coin lookup. No direct adversary queries to the sampling oracle.",
            "coins": "Distance between the random coin table and SHA3 on the actual public key and message frame.",
            "matrix": "All matrix seeds productive in the executable Lean SHAKE256 model. Practical resource bounds and full runtime semantics remain open.",
            "stream": "Arbitrary incremental updates and read sizes refine the same byte stream. C and Python checked on public frames.",
            "adaptive": "The joint route charges the ideal planted table once. Only the earlier delayed route needs fixedError separately.",
            "mlwe": "Bound the positive endpoint excess directly or use the 84 column differences and the terminal transition.",
            "xof": "Bound the adaptive joint fixed-function gap or its four changes including SHA3 coins. Delayed-player estimates do not transfer automatically.",
            "numeric_reports": "Conditional examples only. No concrete security conclusion.",
            "timing_used_in_security_bound": False,
        },
        "profile": "pure public v0.5",
        "constants": EXPECTED_CONSTANTS,
        "wrapper_source_order": list(EXPECTED_DECAPS),
        "native_entries": list(entries),
        "wrapper_call_positions": positions,
        "sources": {
            "python": {"path": "src/vcb_kem/pure_public_v5.py", "sha256": _sha256(PYTHON)},
            "native_c": {"path": "src/vcb_kem/_pke_native.c", "sha256": _sha256(PKE_C)},
            "lean": {"path": "formal/VCB.lean", "sha256": _sha256(LEAN)},
            "params": {"path": "src/vcb_kem/params.py", "sha256": _sha256(PYTHON.with_name("params.py"))},
        },
        "lean_contract": {
            "constants": lean_constants,
            "theorems": lean_theorems,
            "checked_axioms": dependencies,
        },
        "typed_pke_interface": {
            "constants": interface_constants,
            "theorems": interface_theorems,
            "checked_axioms": interface_dependencies,
            "source": {"path": "formal/PKEInterface.lean", "sha256": _sha256(INTERFACE_LEAN)},
        },
        "runtime_pke_qrom_interface": pke_interface_witness,
        "fixed_xof_contract": {
            "checked_axioms": xof_dependencies,
            "source": {"path": "formal/XOFContract.lean", "sha256": _sha256(XOF_LEAN)},
            "report": xof,
        },
        "statement": "Uniform compact seeds, byte codecs, typed C and Python loops, fixed SHA3/SHAKE, all-seed termination, masked replies and per-draw program views. Input errors collapse to rejection by the parser. Source templates and public executions are checked separately. No compiler or whole-program equivalence claim.",
    }
    if functional_only:
        result["schema"] = "vcb-pure-public-v5-functional-v1"
        return result

    # Only the full contract rechecks the older parameterized examples.
    mlwe_dependencies = _checked_module(report, MLWE_LEAN, EXPECTED_MLWE_THEOREMS)
    xof_bridge = json.loads((ROOT / "analysis/results/qrom-pure-public-v5-xof.json").read_bytes())
    mlwe = json.loads((ROOT / "analysis/results/mlwe-bound-certificate.json").read_bytes())
    _check_scenarios(mlwe, xof_bridge, json.loads((ROOT / "analysis/results/qrom-pure-public-v5.json").read_bytes()))
    result["fixed_xof_contract"]["qrom_bridge"] = xof_bridge
    result["mlwe_numeric_witness"] = {
        "checked_axioms": mlwe_dependencies,
        "source": {"path": "formal/MLWENumeric.lean", "sha256": _sha256(MLWE_LEAN)},
        "report": mlwe,
    }
    result["statement"] += " The older MLWE and XOF scenarios do not quantify the adaptive bound."
    return result


def main() -> None:
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--functional-only", action="store_true",
                        help="check program correspondence without loading the numeric scenarios")
    args = parser.parse_args()
    result = verify(functional_only=args.functional_only)
    text = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text, encoding="utf-8", newline="\n")
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
