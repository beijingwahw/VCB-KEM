"""Restricted source matching for the 4x4 matrix sampler.

Render the two bit expressions from each implementation into V5Dynamic.
Only the reviewed loop shapes and operand widths below are supported.
The parser, C compilation, Python interpreter and stream remain trusted.
"""
from __future__ import annotations

import ast
import hashlib
from pathlib import Path
import re

from analysis.v5_dynamic_contract import C_SOURCE, extract
from vcb_kem import params

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "formal/V5Dynamic.lean"
PY = C_SOURCE.with_name("randomness.py")
OPERATORS = {ast.BitOr: "|||", ast.BitAnd: "&&&", ast.LShift: "<<<", ast.RShift: ">>>"}
C_LOOP = """static void sample_matrix(Matrix matrix, const uint8_t seed[32])
{
    static const uint8_t label = 'A';
    uint32_t row;
    uint32_t column;
    for (row = 0; row < K; ++row) {
        for (column = 0; column < K; ++column) {
            Sponge sponge;
            uint32_t accepted = 0;
            xof_init(&sponge, seed, &label, 1u, (uint8_t)row, (uint8_t)column);
            while (accepted < N) {
                uint8_t data[3];
                uint32_t first;
                uint32_t second;
                shake_read(&sponge, data, sizeof(data));
                first = LOW;
                second = HIGH;
                if (first < Q) {
                    matrix[row][column][accepted++] = (uint16_t)first;
                }
                if (second < Q && accepted < N) {
                    matrix[row][column][accepted++] = (uint16_t)second;
                }
                secure_zero(data, sizeof(data));
            }
            secure_zero(&sponge, sizeof(sponge));
        }
    }
}"""
PY_LOOP = """def sample_matrix(seed: bytes, rows: int, columns: int) -> list[list[list[int]]]:
    matrix = []
    for row in range(rows):
        matrix_row = []
        for column in range(columns):
            stream = _xof(seed, b"A", row, column)
            size = 768
            data = stream.digest(size)
            values = []
            offset = 0
            while len(values) < N:
                if offset + 3 > len(data):
                    size *= 2
                    data = stream.digest(size)
                    continue
                first = LOW
                second = HIGH
                offset += 3
                if first < Q:
                    values.append(first)
                if second < Q and len(values) < N:
                    values.append(second)
            matrix_row.append(values)
        matrix.append(matrix_row)
    return matrix"""


def render(node, native):
    if isinstance(node, ast.BinOp) and type(node.op) in OPERATORS:
        left = render(node.left, native)
        right = render(node.right, native)
        return f"({left} {OPERATORS[type(node.op)]} {right})"
    if isinstance(node, ast.Constant) and type(node.value) is int and 0 <= node.value < 32:
        return str(node.value)
    if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name) and node.value.id == "data":
        for i in range(3):
            index = str(i) if native else ("offset" if not i else f"offset + {i}")
            if ast.dump(node.slice) == ast.dump(ast.parse(index, mode="eval").body):
                return "abc"[i] + ".toNat"
    raise ValueError("unsupported matrix operand")


def python_terms(source):
    functions = [f for f in ast.parse(source).body if isinstance(f, ast.FunctionDef) and f.name == "sample_matrix"]
    if len(functions) != 1:
        raise ValueError("unexpected Python sampler")
    fn, = functions
    results = {}
    for stmt in ast.walk(fn):
        if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
            name = stmt.targets[0].id
            if name in ("first", "second"):
                results[name] = render(stmt.value, False)
                stmt.value = ast.Name(id="LOW" if name == "first" else "HIGH", ctx=ast.Load())
    if ast.dump(fn) != ast.dump(ast.parse(PY_LOOP).body[0]):
        raise ValueError("Python matrix control flow")
    return results


def c_terms(source):
    for macro, value in (("K", 4), ("N", 256), ("Q", 3329)):
        if re.findall(rf"^#define {macro} (.*)$", source, re.M) != [f"{value}u"]:
            raise ValueError("matrix dimensions or modulus")
    kernel = extract(source)
    results = {}
    for name, token in (("first", "LOW"), ("second", "HIGH")):
        pattern = rf"(?m)^(\s*{name} = )([^;\n]+);"
        matches = re.findall(pattern, kernel)
        if len(matches) != 1:
            raise ValueError("matrix candidate count")
        raw = matches[0][1]
        # Only the specified promotions of a byte or masked byte are removed.
        raw = re.sub(r"\(uint32_t\)(?=data\[[012]\]|\(data\[1\] (?:& 0x0fu|>> 4)\))", "", raw)
        raw = raw.replace("0x0fu", "15")
        if not re.fullmatch(r"(?:data\[[012]\]|[0-9]|[() &|]|<<|>>)+", raw):
            raise ValueError("unsupported C matrix expression")
        results[name] = render(ast.parse(raw, mode="eval").body, True)
        kernel = re.sub(pattern, rf"\g<1>{token};", kernel)
    if kernel.split() != C_LOOP.split():
        raise ValueError("C matrix control flow")
    return results


def check(c, py, lean):
    if (params.K, params.N, params.Q) != (4, 256, 3329):
        raise ValueError("Python matrix constants")
    native, reference = c_terms(c), python_terms(py)
    if native != reference:
        raise ValueError("matrix expressions disagree")
    for name, decl in (("first", "def low12 (a b : UInt8)"), ("second", "def high12 (b c : UInt8)")):
        term = native[name]
        if not term.startswith("(") or lean.splitlines().count(f"{decl} := {term[1:-1]}") != 1:
            raise ValueError("Lean matrix expressions disagree")
    return native


def verify():
    terms = check(C_SOURCE.read_text(encoding="utf8"), PY.read_text(encoding="utf8"),
                  LEAN.read_text(encoding="utf8"))
    return {"expressions": terms, "lift_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "scope": "Two fixed sampler templates, 8-bit input bytes and 12-bit candidates. Trusted source matching."}
