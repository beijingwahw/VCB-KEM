"""Restricted functional correspondence for the fixed 64-bit Keccak kernel.

The proof checker handles the functional round and incremental byte cursor.
This checker models the exact reviewed C loop bodies, including the moving
temporary in rho/pi. It rejects unreviewed revisions. It does not implement
a C preprocessor, compiler semantics, or a generic parser.
"""
from __future__ import annotations

import json
import re
from pathlib import Path
from analysis.v5_sponge_contract import C, LEAN, tables, digest, require


# Source regions with fixed control flow. Tables are extracted separately.
REGIONS = (
    ("static uint64_t rotate_left(", "static void sponge_absorb_block(",
     "cfd3c30cba919df892bd2add8382ef46549f9f723633247fa93ea9601de44e1c"),
    ("static void sponge_absorb_block(", "static void derive_kdf(",
     "61d665256202017dc37b13f1e7b8928ee87b271b58a2bf8e028c4fcfcdd9234c"),
    ("static void xof_init(", "static uint32_t ct_nonzero(",
     "546f86843e0643e3c96abd265ab7172d3a19aa8699825af6fd3c4bd3566d3807"),
)
SHAPES = (
    "def xor5 (a b c d e : Lane) := a ^^^ b ^^^ c ^^^ d ^^^ e",
    "def parity (s : State) (x : Fin 5) := xor5 (s 0 x) (s 1 x) (s 2 x) (s 3 x) (s 4 x)",
    "def change (s : State) (x : Fin 5) := parity s (x-1) ^^^ (parity s (x+1)).rotateLeft 1",
    "def theta (s : State) : State := let cache := Vector.ofFn (change s) fun y x => s y x ^^^ cache.get x",
    "def rhoPi (s : State) : State := fun y x => let u := x + 3*y (s x u).rotateLeft offsets[5*x.val+u.val]!",
    "def chi (s : State) : State := fun y x => s y x ^^^ ((~~~(s y (x+1))) &&& s y (x+2))",
    "def iota (c : Lane) (s : State) : State := fun y x => s y x ^^^ (if y = 0 ∧ x = 0 then c else 0)",
    "def round (s : State) (c : Lane) := save (iota c (chi (save (rhoPi (theta s)))))",
)


def in_place(destinations, shifts):
    # Each input is a distinct symbolic uint64_t. A tuple represents a
    # width-preserving expression. No random words or digest samples here.
    state = list(range(25))
    parity = [("xor5", *state[x::5]) for x in range(5)]
    for x in range(5):
        change = ("xor", parity[(x+4) % 5], ("rol", parity[(x+1) % 5], 1))
        for j in range(x, 25, 5):
            state[j] = ("xor", state[j], change)
    temporary = state[1]
    for destination, shift in zip(destinations, shifts, strict=True):
        current = state[destination]
        state[destination] = ("rol", temporary, shift)
        temporary = current
    for row in range(0, 25, 5):
        columns = state[row:row+5]
        for j in range(5):
            state[row+j] = ("chi", columns[j], columns[(j+1) % 5], columns[(j+2) % 5])
    state[0] = ("xor", state[0], "round_constant")
    return state


def functional(offsets):
    def parity(x):
        return ("xor5", *(5*y + x % 5 for y in range(5)))

    def rho_pi(y, x):
        u = (x + 3*y) % 5
        lane = 5*(x % 5) + u
        delta = ("xor", parity(u-1), ("rol", parity(u+1), 1))
        word = ("xor", lane, delta)
        return ("rol", word, offsets[lane]) if offsets[lane] else word

    def output(y, x):
        v = ("chi", rho_pi(y, x), rho_pi(y, x+1), rho_pi(y, x+2))
        return ("xor", v, "round_constant") if y == x == 0 else v

    return [output(y, x) for y in range(5) for x in range(5)]


def check(c, lean):
    tables(c, lean)
    for begin, end, expected in REGIONS:
        require(c.count(begin) == c.count(end) == 1, "ambiguous function boundary")
        body = c[c.index(begin):c.index(end)]
        require(digest(body.strip().encode()) == expected, "unsupported C body " + begin)
    definitions = {" ".join(m.split()) for m in re.findall(r"^def [^\n]+(?:\n  [^\n]+)*", lean, re.M)}
    require(set(SHAPES) <= definitions, "unsupported Lean round")
    offsets = [int(n) for n in re.findall(r"\d+", lean.split("def offsets : Array ℕ := #[")[1].split("]")[0])]

    def c_values(name):
        block = c.split(name + "[24] = {")[1].split("};")[0]
        return [int(n) for n in re.findall(r"(\d+)u", block)]

    actual = in_place(c_values("keccak_permutation"), c_values("keccak_rotations"))
    require(actual == functional(offsets), "different lane expressions")
    return digest(json.dumps(actual, separators=(",", ":")).encode())


def verify():
    result = check(C.read_text(encoding="utf8"), LEAN.read_text(encoding="utf8"))
    return {"round_expression_sha256": result, "checker_sha256": digest(Path(__file__).read_bytes()),
            "lanes": 25, "rounds": 24,
            "scope": "Symbolic 64-bit lane expressions on pinned C templates. Source matcher trusted."}
