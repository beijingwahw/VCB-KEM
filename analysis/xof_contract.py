"""Audit the fixed SHAKE-256 calls used by pure-public v0.5.

The script proves the implementation-side facts that can be checked from the
source and deterministic vectors.  The distance between fixed SHAKE and an
ideal programmable XOF remains an explicit input to the security theorem.
"""

from __future__ import annotations

import ast
import hashlib
import json
from fractions import Fraction
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__" and not __package__:
    sys.path[:0] = [str(ROOT), str(ROOT / "src")]

from analysis.qrom import probability

V5 = ROOT / "src/vcb_kem/pure_public_v5.py"
RANDOMNESS = ROOT / "src/vcb_kem/randomness.py"
DOMAIN = b"VCB-KEM-1024/v0.5"
KDF_DOMAIN = DOMAIN + b"/KDF"
REJECT_DOMAIN = DOMAIN + b"/J"
XOF_DOMAIN = b"VCB-KEM-1024/v0.4/X"


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _function(tree: ast.Module, name: str) -> ast.FunctionDef:
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and node.name == name:
            return node
    raise ValueError(f"missing function {name}")


def _call_names(function: ast.FunctionDef) -> list[str]:
    names: list[str] = []
    for node in ast.walk(function):
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Attribute):
                names.append(node.func.attr)
            elif isinstance(node.func, ast.Name):
                names.append(node.func.id)
    return names


def _check_return(function: ast.FunctionDef, expression: str) -> None:
    returns = [node for node in ast.walk(function) if isinstance(node, ast.Return)]
    expected = ast.parse(expression, mode="eval").body
    if (len(returns) != 1 or returns[0] is not function.body[-1]
            or not returns[0].value or ast.dump(returns[0].value) != ast.dump(expected)):
        raise ValueError(f"wrong SHAKE framing in {function.name}")


def _source_checks() -> dict[str, object]:
    v5_tree = ast.parse(V5.read_text(encoding="utf-8"), filename=str(V5))
    randomness_tree = ast.parse(RANDOMNESS.read_text(encoding="utf-8"), filename=str(RANDOMNESS))
    reject_calls = _call_names(_function(v5_tree, "_reject"))
    valid_calls = _call_names(_function(v5_tree, "_derive_key"))
    stream_calls = _call_names(_function(randomness_tree, "_xof"))
    if reject_calls.count("shake_256") != 1 or reject_calls.count("digest") != 1:
        raise ValueError("_reject does not contain exactly one SHAKE-256 digest")
    if valid_calls.count("shake_256") != 1 or valid_calls.count("digest") != 1:
        raise ValueError("_derive_key does not contain exactly one SHAKE-256 digest")
    if stream_calls.count("shake_256") != 1 or stream_calls.count("digest") != 0:
        raise ValueError("_xof source shape changed")
    _check_return(_function(v5_tree, "_derive_key"),
                  'hashlib.shake_256(VERSION_DOMAIN + b"/KDF" + message + ciphertext).digest(SHARED_KEY_BYTES)')
    _check_return(_function(v5_tree, "_reject"),
                  'hashlib.shake_256(VERSION_DOMAIN + b"/J" + z + ciphertext).digest(SHARED_KEY_BYTES)')
    _check_return(_function(randomness_tree, "_xof"),
                  'hashlib.shake_256(DOMAIN + b"/X" + bytes([len(label)]) + label + seed + bytes(indices))')
    domains = (KDF_DOMAIN, REJECT_DOMAIN, XOF_DOMAIN)
    if len({tag[:19] for tag in domains}) != len(domains):
        raise ValueError("overlapping SHAKE domains")
    return {
        "algorithm": "SHAKE256",
        "version_domain": DOMAIN.decode(),
        "valid_domain": KDF_DOMAIN.decode(),
        "reject_domain": REJECT_DOMAIN.decode(),
        "sampling_domain": XOF_DOMAIN.decode(),
        "domains_disjoint": True,
        "prefix_bytes_checked": 19,
        "output_bytes": 32,
        "source_functions": {"_derive_key": valid_calls, "_reject": reject_calls, "_xof": stream_calls},
    }


def _runtime_checks() -> dict[str, str]:
    from vcb_kem import pure_public_v5 as v5
    from vcb_kem import randomness

    if (v5.VERSION_DOMAIN != DOMAIN or randomness.DOMAIN + b"/X" != XOF_DOMAIN
            or v5.SHARED_KEY_BYTES != 32 or v5.REJECT_SEED_BYTES != 64 or v5.MESSAGE_BYTES != 32):
        raise ValueError("unexpected domain or fixed field length")

    message = bytes(range(32))
    ciphertext = bytes((i * 17 + 3) % 256 for i in range(v5.CIPHERTEXT_SIZE))
    z = bytes((255 - i) % 256 for i in range(v5.REJECT_SEED_BYTES))
    expected_valid = hashlib.shake_256(KDF_DOMAIN + message + ciphertext).digest(32)
    expected_reject = hashlib.shake_256(REJECT_DOMAIN + z + ciphertext).digest(32)
    if v5._derive_key(message, ciphertext) != expected_valid:
        raise ValueError("fixed KDF output diverged from SHAKE-256")
    if v5._reject(z, ciphertext) != expected_reject:
        raise ValueError("fixed rejection output diverged from SHAKE-256")
    seed = bytes(range(32))
    stream = randomness._xof(seed, b"A", 3, 1).digest(96)
    expected_stream = hashlib.shake_256(
        b"VCB-KEM-1024/v0.4/X" + bytes([1]) + b"A" + seed + bytes([3, 1])
    ).digest(96)
    if stream != expected_stream:
        raise ValueError("fixed sampling XOF output diverged from SHAKE-256")
    return {
        "kdf_sha256": hashlib.sha256(expected_valid).hexdigest(),
        "reject_sha256": hashlib.sha256(expected_reject).hexdigest(),
        "sampling_sha256": hashlib.sha256(expected_stream).hexdigest(),
    }


def verify(epsilon: Fraction | None = None) -> dict[str, object]:
    if epsilon is not None and (not isinstance(epsilon, Fraction) or not 0 <= epsilon <= 1):
        raise ValueError("epsilon_xof must be a Fraction in [0,1]")
    source = _source_checks()
    runtime = _runtime_checks()
    report: dict[str, object] = {
        "schema": "vcb-fixed-xof-contract-v1",
        "source_hashes": {"pure_public_v5.py": _sha256(V5), "randomness.py": _sha256(RANDOMNESS)},
        "source": source,
        "runtime": runtime,
        "ideal_bridge": {
            "formal_theorem": "VCB.XOF.fixed_bridge_ind_cca",
            "status": "external distance witness required",
            "epsilon_xof": None if epsilon is None else str(epsilon),
            "meaning": "fixed SHAKE-256 versus programmable ideal XOF distinguishing distance",
        },
    }
    return report


def main() -> None:
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--epsilon-xof", type=probability)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = verify(args.epsilon_xof)
    text = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text, encoding="utf-8", newline="\n")
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
