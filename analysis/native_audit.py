from __future__ import annotations

import argparse
import ctypes
from dataclasses import dataclass, field
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from typing import Iterable


ROOT = Path(__file__).resolve().parent.parent
MODULES = ("_bch_native", "_pke_native")
SECRET = "#secret"
CONTROL_KINDS = {"if", "while", "for", "switch", "ternary"}
TYPE_WORDS = {
    "void", "char", "short", "int", "long", "float", "double", "signed", "unsigned",
    "const", "volatile", "static", "extern", "register", "auto", "inline", "restrict",
    "struct", "union", "enum", "size_t", "ssize_t", "Py_ssize_t", "PyObject",
    "int8_t", "int16_t", "int32_t", "int64_t", "uint8_t", "uint16_t", "uint32_t",
    "uint64_t", "intptr_t", "uintptr_t", "PyThreadState", "PyModuleDef", "PyMethodDef",
}
ASSIGNMENTS = {"=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="}
COMPOUND_ASSIGNMENTS = ASSIGNMENTS - {"="}
PYTHON_HANDLE_APIS = {
    "PyBytes_Check", "PyBytes_GET_SIZE", "PyErr_SetString", "PyErr_Format",
    "PyErr_Occurred", "PyArg_UnpackTuple", "Py_DECREF", "Py_XDECREF", "Py_INCREF",
    "Py_XINCREF", "PyBool_FromLong", "PyTuple_Pack", "Py_BuildValue", "PyModule_Create",
    "PyModule_Create2", "PyUnstable_Module_SetGIL", "PyLong_Check", "PyLong_AsLong",
    "Py_BEGIN_ALLOW_THREADS", "Py_END_ALLOW_THREADS",
}
PUBLIC_PARAMETERS = {"length", "expected_length", "label_length", "polynomial_count", "width", "transpose"}
PUBLIC_INPUTS = {("sample_matrix", "seed")}
PUBLIC_ARRAYS = {
    ("generate_key_core", "rho"),
    ("generate_key_core", "matrix"),
    ("generate_key_core", "encapsulation_key"),
    ("sample_matrix", "matrix"),
    ("matrix_ntt", "matrix"),
    ("encrypt_core", "matrix"),
    ("encrypt_core", "ciphertext"),
    ("encrypt_core", "encapsulation_key"),
    ("native_encrypt", "encapsulation_key"),
    ("native_decrypt", "ciphertext"),
}
SECRET_WRITES = {("decode_validated", "valid"): "#valid"}
API_SECRETS = {
    "native_encode_block": {"argument": "#message"},
    "native_generate_key": {"argument": "#d"},
    "native_encrypt": {"message_object": "#message", "coins_object": "#coins"},
    "native_decrypt": {"secret_object": "#secret_key"},
    "native_select": {"valid_object": "#valid_key", "reject_object": "#reject_key"},
    "native_derive_coins": {"message_object": "#message"},
    "native_derive_key": {"message_object": "#message"},
    "native_finish": {"message_object": "#message", "z_object": "#z"},
}
PUBLIC_OUTPUT_BUFFERS = {
    ("native_generate_key", "encapsulation_key"),
    ("native_encrypt", "result"),
}
REQUIRED_FUNCTIONS = {
    "_bch_native": {
        "secure_zero", "ct_select32", "ct_select8", "native_encode_block", "native_decode_block",
    },
    "_pke_native": {
        "secure_zero", "ct_select32", "ct_select8", "derive_kdf", "generate_key_core",
        "encrypt_core", "decrypt_core", "native_generate_key", "native_encrypt",
        "native_decrypt", "native_select", "native_derive_coins", "native_derive_key",
        "native_finish",
    },
}
REQUIRED_ZERO_TARGETS = {
    "ct_select32": {"left", "right", "mask"},
    "ct_select8": {"left", "right", "mask"},
    "keccak_permute": {"temporary", "current"},
    "decrypt_core": {"valid", "all_valid"},
    "native_decode_block": {"output", "valid", "output_object"},
    "native_generate_key": {"secret_key"},
    "native_select": {"selected", "mask", "match"},
    "native_derive_coins": {"output"},
    "native_derive_key": {"output"},
    "native_finish": {"valid_key", "reject_key", "selected", "mask", "match", "sponge"},
}
LIMITATIONS = [
    "This is a conservative C11 lexical/function-level data-flow diagnostic plus mapped native-code checks, not a formal proof of machine-code information-flow security.",
    "The C model is intentionally incomplete: unsupported constructs and unknown calls fail closed; path feasibility, precise bit widths, pointer aliasing beyond the modeled roots, and all C undefined behavior are not proven.",
    "CPython C API calls are trusted only at the enumerated handle, status, validation, and bytes-output boundaries; CPython internals and interpreter behavior are outside the analysis.",
    "Compiler internals, optimization correctness, inline/source-map fidelity, loaders, imported libraries, and unresolved or unmappable code paths remain trusted or explicitly reported as limitations.",
    "Source-line/address correlation and zero-store/call checks do not establish a complete machine-level taint proof and cannot rule out every compiler transformation or speculative path.",
    "Direct secure_zero evidence is limited to exact call targets, straight-line stack-pointer and constant-length argument origins, zero-store coverage of reachable normal returns, and exact entry-zero-length exits; it does not prove every byte or every secret copy is erased, and public division exceptions bind only to exact mapped C operands and lines.",
    "MSVC inline cleanup evidence is restricted to exact one-byte fixed-count loops, unique loop CFG predecessors, source-line association, and must-dataflow stack addresses, counters, and zero values under the Win64 register-preservation ABI. Structure sizes use only supported natural-alignment fields and the target pointer width; packed or unsupported layouts remain unproven.",
    "Public fixed-loop backedges require source scopes, parsed backward targets, public bounds, matching counter updates, and inline mappings; alias/range guards use nearby comparisons/address calculations, not full register-level machine taint analysis.",
    "Inlined KDF evidence requires caller-line association plus callee secret-data source-line coverage; it does not prove all optimized instructions implement the source algorithm.",
    "Optimized ct_mask arithmetic evidence is restricted to the exact 0u-bit source semantics and checked scalar/SIMD data-flow patterns with nearby caller lines or a bounded caller-line bracket; it is not general disassembly taint proof.",
    "AArch64 supplementary cleanup evidence is restricted to bound DWARF types, stack locations, verified zero origins, exact byte coverage and limited control flow. Merged source-line-only mappings and exact no-return paths are not full call-frame, erase-on-abort or constant-time proofs.",
    "Microarchitectural effects, including speculation, cache/BPU behavior, power, electromagnetic leakage, and fault attacks, are outside this control-flow audit.",
]


def sha256(content: bytes) -> str:
    return hashlib.sha256(content).hexdigest()


@dataclass(frozen=True)
class Token:
    text: str
    line: int


@dataclass(frozen=True)
class SizeProof:
    expression: str
    byte_count: int | None = None
    type_name: str = ""
    whole_type: bool = False


@dataclass
class Variable:
    kind: str = "scalar"
    type_name: str = ""
    static: bool = False
    parameter: bool = False
    pointer: bool = False
    size: SizeProof | None = None


@dataclass
class Value:
    deps: frozenset[str] = frozenset()
    buffer: frozenset[str] | None = None
    size: SizeProof | None = None


@dataclass
class State:
    values: dict[str, frozenset[str]] = field(default_factory=dict)
    buffers: dict[str, frozenset[str]] = field(default_factory=dict)
    variables: dict[str, Variable] = field(default_factory=dict)
    cleaned: set[str] = field(default_factory=set)
    buffer_sizes: dict[str, SizeProof] = field(default_factory=dict)
    addresses: dict[str, frozenset[str]] = field(default_factory=dict)

    def clone(self) -> State:
        return State(
            dict(self.values), dict(self.buffers), dict(self.variables), set(self.cleaned),
            dict(self.buffer_sizes), dict(self.addresses),
        )

    def key(self) -> tuple:
        return (
            tuple(sorted((name, tuple(sorted(value))) for name, value in self.values.items())),
            tuple(sorted((name, tuple(sorted(value))) for name, value in self.buffers.items())),
            tuple(sorted(self.cleaned)),
            tuple(sorted(self.buffer_sizes.items())),
            tuple(sorted((name, tuple(sorted(value))) for name, value in self.addresses.items())),
        )


@dataclass
class Function:
    name: str
    return_type: str
    parameters: list[tuple[str, Variable]]
    body: list[Token]
    line: int
    end_line: int


@dataclass
class Summary:
    returned: frozenset[str] = frozenset()
    outputs: dict[str, frozenset[str]] = field(default_factory=dict)
    written: set[str] = field(default_factory=set)
    cleaned: set[str] = field(default_factory=set)

    def key(self) -> tuple:
        return (
            tuple(sorted(self.returned)),
            tuple(sorted((name, tuple(sorted(value))) for name, value in self.outputs.items())),
            tuple(sorted(self.written)),
            tuple(sorted(self.cleaned)),
        )


@dataclass
class Target:
    kind: str
    name: str
    partial: bool = False
    public_metadata: bool = False


def _join_states(states: Iterable[State]) -> State | None:
    items = list(states)
    if not items:
        return None
    result = items[0].clone()
    for other in items[1:]:
        for name in set(result.values) | set(other.values):
            result.values[name] = result.values.get(name, frozenset()) | other.values.get(name, frozenset())
        for name in set(result.buffers) | set(other.buffers):
            result.buffers[name] = result.buffers.get(name, frozenset()) | other.buffers.get(name, frozenset())
        for name in set(result.addresses) | set(other.addresses):
            result.addresses[name] = result.addresses.get(name, frozenset()) | other.addresses.get(name, frozenset())
        result.cleaned.intersection_update(other.cleaned)
        result.buffer_sizes = {
            name: proof
            for name, proof in result.buffer_sizes.items()
            if other.buffer_sizes.get(name) == proof
        }
        result.variables.update(other.variables)
    return result


def _lex(source: str) -> list[Token]:
    tokens: list[Token] = []
    index = 0
    line = 1
    directive = False
    length = len(source)
    multi_operators = (
        ">>=", "<<=", "...", "->", "++", "--", "==", "!=", "<=", ">=", "&&", "||",
        "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<", ">>", "##",
    )
    while index < length:
        char = source[index]
        if char == "\n":
            line += 1
            directive = False
            index += 1
            continue
        if char.isspace():
            index += 1
            continue
        if directive:
            if char == "\\" and index + 1 < length and source[index + 1] == "\n":
                index += 2
                line += 1
            else:
                index += 1
            continue
        if char == "#":
            directive = True
            index += 1
            continue
        if source.startswith("//", index):
            end = source.find("\n", index + 2)
            index = length if end < 0 else end
            continue
        if source.startswith("/*", index):
            end = source.find("*/", index + 2)
            if end < 0:
                raise ValueError(f"unterminated comment at line {line}")
            line += source.count("\n", index, end + 2)
            index = end + 2
            continue
        if char in ('"', "'"):
            quote = char
            start_line = line
            index += 1
            value = [quote]
            while index < length:
                char = source[index]
                value.append(char)
                index += 1
                if char == "\\" and index < length:
                    value.append(source[index])
                    if source[index] == "\n":
                        line += 1
                    index += 1
                    continue
                if char == quote:
                    break
                if char == "\n":
                    raise ValueError(f"unterminated literal at line {start_line}")
            else:
                raise ValueError(f"unterminated literal at line {start_line}")
            tokens.append(Token("".join(value), start_line))
            continue
        if char.isalpha() or char == "_" or ord(char) > 127:
            end = index + 1
            while end < length and (source[end].isalnum() or source[end] == "_" or ord(source[end]) > 127):
                end += 1
            tokens.append(Token(source[index:end], line))
            index = end
            continue
        if char.isdigit() or (char == "." and index + 1 < length and source[index + 1].isdigit()):
            end = index + 1
            while end < length and (source[end].isalnum() or source[end] in "._"):
                end += 1
            tokens.append(Token(source[index:end], line))
            index = end
            continue
        operator = next((item for item in multi_operators if source.startswith(item, index)), None)
        if operator is not None:
            tokens.append(Token(operator, line))
            index += len(operator)
            continue
        tokens.append(Token(char, line))
        index += 1
    return tokens


def _matching(tokens: list[Token], start: int, opening: str = "(", closing: str = ")") -> int:
    depth = 0
    pairs = {"(": ")", "[": "]", "{": "}"}
    for index in range(start, len(tokens)):
        text = tokens[index].text
        if text in pairs:
            depth += 1
        elif text in pairs.values():
            depth -= 1
            if depth == 0:
                if text != closing:
                    raise ValueError(f"unbalanced {text} at line {tokens[index].line}")
                return index
    raise ValueError(f"unclosed {opening} at line {tokens[start].line}")


def _split(tokens: list[Token], delimiter: str = ",") -> list[list[Token]]:
    result: list[list[Token]] = []
    start = 0
    depths = {"(": 0, "[": 0, "{": 0}
    pairs = {")": "(", "]": "[", "}": "{"}
    for index, token in enumerate(tokens):
        text = token.text
        if text in depths:
            depths[text] += 1
        elif text in pairs:
            depths[pairs[text]] -= 1
        elif text == delimiter and not any(depths.values()):
            result.append(tokens[start:index])
            start = index + 1
    result.append(tokens[start:])
    return result


def _tokens_text(tokens: list[Token]) -> str:
    return " ".join(token.text for token in tokens)


def _strip_outer(tokens: list[Token]) -> list[Token]:
    while len(tokens) >= 2 and tokens[0].text == "(" and _matching(tokens, 0) == len(tokens) - 1:
        tokens = tokens[1:-1]
    return tokens


def _is_cast(tokens: list[Token], types: set[str]) -> bool:
    if not tokens:
        return False
    words = [token.text for token in tokens if re.fullmatch(r"[A-Za-z_]\w*", token.text)]
    if not words or any(word not in types and word not in TYPE_WORDS for word in words):
        return False
    return all(token.text in {"(", ")", "[", "]", "*", "const", "volatile", "struct", "unsigned", "signed", "long", "short"} or re.fullmatch(r"[A-Za-z_]\w*", token.text) for token in tokens)


def _constant_integer(
    tokens: list[Token],
    macro_values: dict[str, int],
    type_sizes: dict[str, int],
    types: set[str],
) -> int | None:
    index = 0
    precedence = {"|": 1, "^": 2, "&": 3, "<<": 4, ">>": 4, "+": 5, "-": 5, "*": 6, "/": 6, "%": 6}

    def unary() -> int | None:
        nonlocal index
        if index < len(tokens) and tokens[index].text in {"+", "-", "~", "!"}:
            operator = tokens[index].text
            index += 1
            value = unary()
            if value is None:
                return None
            return value if operator == "+" else -value if operator == "-" else ~value if operator == "~" else int(not value)
        return primary()

    def primary() -> int | None:
        nonlocal index
        if index >= len(tokens):
            return None
        text = tokens[index].text
        if text == "(":
            end = _matching(tokens, index)
            inside = tokens[index + 1:end]
            index = end + 1
            if _is_cast(inside, types):
                return unary()
            return _constant_integer(inside, macro_values, type_sizes, types)
        if text == "sizeof":
            if index + 1 >= len(tokens) or tokens[index + 1].text != "(":
                return None
            end = _matching(tokens, index + 1)
            inside = tokens[index + 2:end]
            if not _is_cast(inside, types) or any(token.text in {"*", "[", "]"} for token in inside):
                return None
            type_name = next((token.text for token in reversed(inside) if token.text in types), "")
            index = end + 1
            return type_sizes.get(type_name)
        if re.fullmatch(r"(?:0[xX][0-9A-Fa-f]+|[0-9]+)[uUlL]*", text):
            index += 1
            return int(re.sub(r"[uUlL]+$", "", text), 0)
        if text in macro_values:
            index += 1
            return macro_values[text]
        return None

    def expression(minimum: int = 1) -> int | None:
        nonlocal index
        left = unary()
        if left is None:
            return None
        while index < len(tokens) and precedence.get(tokens[index].text, 0) >= minimum:
            operator = tokens[index].text
            priority = precedence[operator]
            index += 1
            right = expression(priority + 1)
            if right is None:
                return None
            if operator == "+":
                left += right
            elif operator == "-":
                left -= right
            elif operator == "*":
                left *= right
            elif operator in {"/", "%"}:
                if right == 0:
                    return None
                quotient = abs(left) // abs(right)
                quotient = -quotient if (left < 0) != (right < 0) else quotient
                left = quotient if operator == "/" else left - quotient * right
            elif operator in {"<<", ">>"}:
                if right < 0 or operator == "<<" and left < 0:
                    return None
                left = left << right if operator == "<<" else left >> right
            elif operator == "&":
                left &= right
            elif operator == "^":
                left ^= right
            else:
                left |= right
        return left

    try:
        result = expression()
        return result if result is not None and index == len(tokens) else None
    except (ValueError, IndexError, OverflowError):
        return None


class CModel:
    def __init__(
        self,
        source: str,
        module: str,
        secret_inputs: dict[str, tuple[str, ...]] | None = None,
        pointer_bits: int | None = None,
    ):
        if pointer_bits not in {None, 32, 64}:
            raise ValueError("pointer_bits must be 32, 64, or None")
        self.source = source
        self.module = module
        self.pointer_bits = pointer_bits
        self.tokens = _lex(source)
        self.functions: dict[str, Function] = {}
        self.types = set(TYPE_WORDS)
        self.type_byte_counts = {
            "char": 1,
            "int8_t": 1, "uint8_t": 1,
            "int16_t": 2, "uint16_t": 2,
            "int32_t": 4, "uint32_t": 4,
            "int64_t": 8, "uint64_t": 8,
        }
        if pointer_bits is not None:
            for name in ("size_t", "ssize_t", "Py_ssize_t"):
                self.type_byte_counts[name] = pointer_bits // 8
        self.type_alignments = dict(self.type_byte_counts)
        self.array_types: set[str] = set()
        self.sponge_types: set[str] = set()
        self.macros = {
            "NULL", "METH_O", "METH_VARARGS", "METH_NOARGS", "PyModuleDef_HEAD_INIT",
            "PyExc_TypeError", "PyExc_ValueError", "VCB_SOURCE_SHA256", "VCB_PYTHON_SHA256",
            "VCB_BUILD_ABI", "VCB_POINTER_BITS", "VCB_LITTLE_ENDIAN",
            "VCB_NOINLINE", "VCB_NOOPTIMIZE", "VCB_OPTIMIZE", "Py_MOD_GIL_NOT_USED",
        }
        self.globals: set[str] = set()
        self.macro_values: dict[str, int] = {}
        self.global_violations: list[dict[str, object]] = []
        self.secret_inputs = secret_inputs or {}
        self.summaries = {name: Summary() for name in self.functions}
        self.reports: dict[str, dict[str, object]] = {}
        self._validate_preprocessor()
        self._collect_declarations()
        self.summaries = {name: Summary() for name in self.functions}

    def _validate_preprocessor(self) -> None:
        conditional = list(re.finditer(r"(?ms)^\s*#\s*if(?:def|ndef)?\b.*?^\s*#\s*endif\b[^\n]*", self.source))
        for match in conditional:
            block = re.sub(r"\\\r?\n", "", match.group(0))
            compact = re.sub(r"\s+", "", block)
            guard = (
                "#if!defined(VCB_SOURCE_SHA256)||!defined(VCB_PYTHON_SHA256)||"
                "!defined(VCB_BUILD_ABI)||!defined(VCB_POINTER_BITS)||"
                "!defined(VCB_LITTLE_ENDIAN)"
            )
            attribute_guard = (
                '#ifdefined(_MSC_VER)'
                '#defineVCB_NOINLINE__declspec(noinline)'
                '#defineVCB_NOOPTIMIZE__pragma(optimize("",off))'
                '#defineVCB_OPTIMIZE__pragma(optimize("",on))'
                '#elifdefined(__clang__)'
                '#defineVCB_NOINLINE__attribute__((noinline))'
                '#defineVCB_NOOPTIMIZE__attribute__((optnone))'
                '#defineVCB_OPTIMIZE'
                '#elifdefined(__GNUC__)'
                '#defineVCB_NOINLINE__attribute__((noinline))'
                '#defineVCB_NOOPTIMIZE__attribute__((optimize("O0")))'
                '#defineVCB_OPTIMIZE'
                '#else#error"VCBnativesourcesrequireMSVC,Clang,orGCC"#endif'
            )
            gil_guard = (
                "#ifdefPy_GIL_DISABLED"
                "if(PyUnstable_Module_SetGIL(module,Py_MOD_GIL_NOT_USED)<0){"
                "Py_DECREF(module);returnNULL;}"
                "#endif"
            )
            if (
                not re.fullmatch(re.escape(guard) + r'#error"[^"]*"#endif', compact)
                and compact != attribute_guard
                and compact != gil_guard
            ):
                self.global_violations.append(self._violation("unsupported_conditional_compilation", "<translation-unit>", self.source.count("\n", 0, match.start()) + 1, "only the exact provenance, compiler-attribute, and free-threaded GIL guards are modeled"))
        remaining = self.source
        for match in reversed(conditional):
            remaining = remaining[:match.start()] + remaining[match.end():]
        for match in re.finditer(r"(?m)^\s*#\s*(if|ifdef|ifndef|elif|else)\b", remaining):
            self.global_violations.append(self._violation("unsupported_conditional_compilation", "<translation-unit>", self.source.count("\n", 0, match.start()) + 1, match.group(0).strip()))
        for match in re.finditer(r"(?m)^[ \t]*#[ \t]*define[ \t]+([A-Za-z_]\w*)(\([^\n]*?\))?[ \t]*([^\n]*)", self.source):
            if match.group(2):
                self.global_violations.append(self._violation("unsupported_function_macro", "<translation-unit>", self.source.count("\n", 0, match.start()) + 1, match.group(1)))
            replacement = match.group(3).strip()
            attribute_values = {
                "__declspec(noinline)", '__pragma(optimize("",off))', '__pragma(optimize("",on))',
                "__attribute__((noinline))", "__attribute__((optnone))", '__attribute__((optimize("O0")))',
            }
            normalized = re.sub(r"\s+", "", replacement)
            if replacement and not re.fullmatch(r"(?:0[xX][0-9A-Fa-f]+|[0-9]+)[uUlL]*", replacement) and not (match.group(1) in {"VCB_NOINLINE", "VCB_NOOPTIMIZE", "VCB_OPTIMIZE"} and normalized in attribute_values):
                self.global_violations.append(self._violation("unsupported_macro_value", "<translation-unit>", self.source.count("\n", 0, match.start()) + 1, f"{match.group(1)} must be empty, a public integer literal, or an exact compiler attribute"))

    def _collect_declarations(self) -> None:
        for match in re.finditer(r"(?m)^\s*#\s*define\s+([A-Za-z_]\w*)[ \t]*([^\n]*)", self.source):
            self.macros.add(match.group(1))
            replacement = match.group(2).strip()
            if re.fullmatch(r"(?:0[xX][0-9A-Fa-f]+|[0-9]+)[uUlL]*", replacement):
                self.macro_values[match.group(1)] = int(re.sub(r"[uUlL]+$", "", replacement), 0)
        for match in re.finditer(r"\btypedef\s+([^;{}]+?)\s+([A-Za-z_]\w*)\s*(\[[^;]*\])?\s*;", self.source):
            base, alias, dimensions = match.groups()
            self.types.add(alias)
            base_tokens = _lex(base)
            base_type = next((token.text for token in reversed(base_tokens) if token.text in self.types), "")
            pointer_alias = any(token.text == "*" for token in base_tokens)
            if pointer_alias:
                byte_count = self.pointer_bits // 8 if self.pointer_bits is not None else None
                base_alignment = byte_count
            else:
                byte_count = self.type_byte_counts.get(base_type)
                base_alignment = self.type_alignments.get(base_type)
            if dimensions:
                self.array_types.add(alias)
                for dimension in re.finditer(r"\[([^]]*)\]", dimensions):
                    bound = _constant_integer(_lex(dimension.group(1)), self.macro_values, self.type_byte_counts, self.types)
                    byte_count = byte_count * bound if byte_count is not None and bound is not None else None
            if byte_count is not None:
                self.type_byte_counts[alias] = byte_count
            if base_alignment is not None:
                self.type_alignments[alias] = base_alignment
        for match in re.finditer(r"\btypedef\s+struct(?:\s+[A-Za-z_]\w*)?\s*\{(.*?)\}\s*([A-Za-z_]\w*)\s*;", self.source, re.DOTALL):
            body, alias = match.groups()
            self.types.add(alias)
            self.sponge_types.add(alias)
            layout = self._struct_layout(body)
            if layout is not None:
                byte_count, alignment = layout
                self.type_byte_counts[alias] = byte_count
                self.type_alignments[alias] = alignment
        index = 0
        header_start = 0
        while index < len(self.tokens):
            text = self.tokens[index].text
            if text == ";":
                header = self.tokens[header_start:index]
                self._collect_global_names(header)
                header_start = index + 1
            elif text == "{":
                end = _matching(self.tokens, index, "{", "}")
                header = self.tokens[header_start:index]
                function = self._parse_function(header, self.tokens[index + 1:end], end)
                if function is not None:
                    self.functions[function.name] = function
                else:
                    self._collect_global_names(header)
                index = end
                header_start = end + 1
            elif text == "}":
                header_start = index + 1
            index += 1

    def _struct_layout(self, body: str) -> tuple[int, int] | None:
        if re.search(r"(?m)^\s*#\s*pragma\s+pack\b|__attribute__\s*\(\(\s*(?:packed|aligned)\b|__declspec\s*\(\s*align\b", self.source):
            return None
        if re.search(r"\b(?:_Alignas|alignas)\b", body):
            return None
        tokens = _lex(body)
        if any(token.text in {"{", "}", ":"} for token in tokens):
            return None
        declarations = []
        start = 0
        for index, token in enumerate(tokens):
            if token.text == ";":
                declarations.append(tokens[start:index])
                start = index + 1
        if start != len(tokens) or not declarations:
            return None
        offset = 0
        alignment = 1
        for declaration in declarations:
            for field in _split(declaration):
                parsed = self._parse_declarator(field)
                if parsed is None:
                    return None
                _, variable = parsed
                if variable.static:
                    return None
                if variable.pointer:
                    if self.pointer_bits is None:
                        return None
                    field_size = self.pointer_bits // 8
                    field_alignment = field_size
                else:
                    field_size = variable.size.byte_count if variable.size else None
                    field_alignment = self.type_alignments.get(variable.type_name)
                if field_size is None or field_size <= 0 or field_alignment is None or field_alignment <= 0:
                    return None
                offset = (offset + field_alignment - 1) // field_alignment * field_alignment
                offset += field_size
                alignment = max(alignment, field_alignment)
        return (offset + alignment - 1) // alignment * alignment, alignment

    def _collect_global_names(self, tokens: list[Token]) -> None:
        if not tokens or tokens[0].text in {"#", "_Static_assert"}:
            return
        for index, token in enumerate(tokens):
            if not re.fullmatch(r"[A-Za-z_]\w*", token.text):
                continue
            if token.text in self.types or token.text in self.macros:
                continue
            if index + 1 < len(tokens) and tokens[index + 1].text in {";", "=", "[", ","}:
                self.globals.add(token.text)

    def _parse_function(self, header: list[Token], body: list[Token], closing: int) -> Function | None:
        if not header or header[-1].text != ")":
            return None
        depth = 0
        opening = None
        for index in range(len(header) - 1, -1, -1):
            if header[index].text == ")":
                depth += 1
            elif header[index].text == "(":
                depth -= 1
                if depth == 0:
                    opening = index
                    break
        if opening is None or opening == 0:
            return None
        name = header[opening - 1].text
        if not re.fullmatch(r"[A-Za-z_]\w*", name) or name in {"if", "for", "while", "switch", "sizeof"}:
            return None
        parameters: list[tuple[str, Variable]] = []
        parameter_tokens = header[opening + 1:-1]
        if _tokens_text(parameter_tokens) not in {"", "void"}:
            for declaration in _split(parameter_tokens):
                parsed = self._parse_declarator(declaration, parameter=True)
                if parsed is None:
                    self.global_violations.append(self._violation("unsupported_parameter", name, header[0].line, _tokens_text(declaration)))
                    continue
                parameters.append(parsed)
        end_line = self.tokens[closing].line if closing < len(self.tokens) else (body[-1].line if body else header[0].line)
        return Function(name, _tokens_text(header[:opening - 1]), parameters, body, header[0].line, end_line)

    def _parse_declarator(self, tokens: list[Token], parameter: bool = False) -> tuple[str, Variable] | None:
        if not tokens:
            return None
        identifiers = [token for token in tokens if re.fullmatch(r"[A-Za-z_]\w*", token.text)]
        candidates = [token for token in identifiers if token.text not in self.types and token.text not in self.macros]
        if not candidates:
            return None
        name = candidates[-1].text
        name_index = next(index for index in range(len(tokens) - 1, -1, -1) if tokens[index].text == name)
        if any(token.text == "(" for token in tokens[name_index + 1:]):
            return None
        type_tokens = tokens[:name_index]
        type_name = next((token.text for token in reversed(type_tokens) if token.text in self.types), "")
        suffix = tokens[name_index + 1:]
        has_dimensions = any(token.text == "[" for token in suffix)
        is_array = has_dimensions or type_name in self.array_types
        is_sponge = type_name in self.sponge_types
        is_pointer = any(token.text == "*" for token in type_tokens)
        kind = "sponge" if is_sponge else "array" if is_array else "pointer" if is_pointer else "handle" if type_name == "PyObject" else "scalar"
        byte_count = self.type_byte_counts.get(type_name)
        for index, token in enumerate(suffix):
            if token.text != "[":
                continue
            end = _matching(suffix, index, "[", "]")
            bound = _constant_integer(suffix[index + 1:end], self.macro_values, self.type_byte_counts, self.types)
            byte_count = byte_count * bound if byte_count is not None and bound is not None else None
        size = None
        if is_pointer and is_sponge:
            size = SizeProof(f"sizeof(*{name})", byte_count, type_name, True)
        elif not is_pointer and not (parameter and is_array):
            size = SizeProof(f"sizeof({name})", byte_count, type_name, not has_dimensions)
        return name, Variable(kind, type_name, any(token.text == "static" for token in type_tokens), parameter, is_pointer, size)

    def analyze(self) -> dict[str, object]:
        previous = None
        converged = False
        for _ in range(64):
            for function in self.functions.values():
                analyzer = FunctionAnalyzer(self, function)
                self.reports[function.name] = analyzer.run()
            current = {name: summary.key() for name, summary in self.summaries.items()}
            if current == previous:
                converged = True
                break
            previous = current
        if not converged:
            self.global_violations.append(self._violation("fixpoint_limit", "<translation-unit>", 0, "interprocedural summaries did not converge"))
        violations = list(self.global_violations)
        functions = {}
        for name, report in self.reports.items():
            violations.extend(report["violations"])
            functions[name] = {key: value for key, value in report.items() if key != "violations"}
        for name in REQUIRED_FUNCTIONS.get(self.module, set()):
            if name not in self.functions:
                violations.append(self._violation("missing_source_function", "<translation-unit>", 0, name))
        for name, required in REQUIRED_ZERO_TARGETS.items():
            if name not in self.functions:
                continue
            present = {call["target"] for call in self.reports[name]["secure_zero_calls"]}
            for target in sorted(required - present):
                violations.append(self._violation("missing_required_secure_zero", name, self.functions[name].line, target))
        result = {
            "module": self.module,
            "passed": not violations,
            "functions": functions,
            "violations": sorted(violations, key=lambda item: (str(item["function"]), int(item["line"]), str(item["kind"]), str(item["detail"]))),
            "public_reclassifications": self.public_reclassifications(),
        }
        focused = self._focused_checks(result)
        result["focused_checks"] = focused
        if any(not check["passed"] for check in focused):
            result["passed"] = False
        return result

    def public_reclassifications(self) -> list[dict[str, str]]:
        entries = [
            {"boundary": "PyObject handles and listed CPython status/handle APIs", "classification": "public handle/status; pointed-to bytes are tracked separately"},
            {"boundary": "PyBytes_FromStringAndSize return object", "classification": "public handle with separately tracked intended output content"},
            {"boundary": "get_bytes return status", "classification": "public type/length validation"},
            {"boundary": "validate_native_bits/validate_packed12 at native API validation call sites and validate_native_bits invalid branch", "classification": "public domain-validation status only"},
            {"boundary": "parse_match internal PyLong conversion and native_select/native_finish match<0 error branches", "classification": "public invalid-input validation; successful match remains secret"},
            {"boundary": "Sponge.used and Sponge.squeezed", "classification": "public position/length metadata"},
            {"boundary": "constant loop bounds, lengths, and transpose", "classification": "public only with empty dependencies at both definition and every internal call site"},
            {"boundary": "sample_matrix.seed", "classification": "public rho only; every call site is checked for empty secret dependencies"},
            {"boundary": "encrypt_core ciphertext and generate_key_core encapsulation_key/rho/matrix", "classification": "explicit public outputs and public rho matrix"},
            {"boundary": "caller-owned input/output buffers and intended Python bytes outputs", "classification": "not required to be locally secure_zeroed; taint is still propagated"},
        ]
        entries.extend({"boundary": f"{function}.{name}", "classification": "explicit public array/output"} for function, name in sorted(PUBLIC_ARRAYS))
        return entries

    def _focused_checks(self, result: dict[str, object]) -> list[dict[str, object]]:
        checks: list[dict[str, object]] = []

        def add(name: str, passed: bool, detail: str) -> None:
            checks.append({"name": name, "passed": bool(passed), "detail": detail})
            if not passed:
                result["violations"].append(self._violation("focused_check", "<translation-unit>", 0, f"{name}: {detail}"))

        if self.module != "_pke_native" or not self.functions:
            return checks
        functions = result["functions"]
        for name in ("native_select", "native_finish"):
            report = functions.get(name)
            if not report:
                add(f"{name}_present", False, "required selection function is missing")
                continue
            local = report["local_dependencies"]
            selected = set(local.get("selected", []))
            mask = set(local.get("mask", []))
            expected = {"#match"}
            add(f"{name}_match_mask", expected <= mask and expected <= selected, f"selected={sorted(selected)}, mask={sorted(mask)}")
        finish = functions.get("native_finish")
        if finish:
            local = finish["local_dependencies"]
            valid = set(local.get("valid_key", []))
            reject = set(local.get("reject_key", []))
            selected = set(local.get("selected", []))
            add("native_finish_valid_kdf", "#message" in valid, f"valid_key={sorted(valid)}")
            add("native_finish_reject_kdf", "#z" in reject, f"reject_key={sorted(reject)}")
            add("native_finish_dual_selection", valid | reject | {"#match"} <= selected, f"selected={sorted(selected)}")
            calls = finish["internal_calls"]
            derive = [call for call in calls if call["callee"] == "derive_kdf"]
            reject_reads = [call for call in calls if call["callee"] == "shake_read" and len(call["targets"]) > 1 and call["targets"][1] == "reject_key"]
            add("native_finish_two_kdf_constructions", len(derive) == 1 and bool(reject_reads), f"derive_kdf={len(derive)}, reject_shake_read={len(reject_reads)}")
        select = functions.get("native_select")
        if select:
            local = select["local_dependencies"]
            selected = set(local.get("selected", []))
            add("native_select_both_keys", {"#valid_key", "#reject_key"} <= selected, f"selected={sorted(selected)}")
        generate = functions.get("generate_key_core")
        if generate:
            outputs = generate["summary"]["outputs"]
            add("generate_key_public_ek", not set(outputs.get("encapsulation_key", [])), "encapsulation_key must remain explicitly public")
            add("generate_key_secret_sk", "d" in set(outputs.get("secret_key", [])), f"secret_key={outputs.get('secret_key', [])}")
        matrix_calls = [
            (name, call)
            for name, report in functions.items()
            for call in report["internal_calls"]
            if call["callee"] == "sample_matrix"
        ]
        bad_matrix_calls = [
            f"{name}:{call['line']}"
            for name, call in matrix_calls
            if len(call["dependencies"]) < 2 or call["dependencies"][1]
        ]
        add("sample_matrix_public_rho", bool(matrix_calls) and not bad_matrix_calls, f"non-public seed call sites={bad_matrix_calls}")
        return checks

    @staticmethod
    def _violation(kind: str, function: str, line: int, detail: str) -> dict[str, object]:
        return {"kind": kind, "function": function, "line": int(line), "detail": detail}


class FunctionAnalyzer:
    def __init__(self, model: CModel, function: Function):
        self.model = model
        self.function = function
        self.summary = Summary()
        self.violations: list[dict[str, object]] = []
        self.violation_keys: set[tuple] = set()
        self.secret_lines: set[int] = set()
        self.controls: dict[int, dict[str, object]] = {}
        self.public_loops: dict[tuple[int, int, int, str], dict[str, object]] = {}
        self.public_machine_lines: set[int] = set()
        self.public_memory_lines: set[int] = set()
        self.division_operations: dict[tuple[int, str], dict[str, object]] = {}
        self.secure_zero_calls: list[dict[str, object]] = []
        self.internal_calls: list[dict[str, object]] = []
        self.exits: list[State] = []
        self.exit_returns: list[frozenset[str]] = []
        self.return_expressions: list[dict[str, object]] = []
        self.written_parameters: set[str] = set()
        self.local_dependencies: dict[str, set[str]] = {}
        self.max_loop_iterations = 0

    def run(self) -> dict[str, object]:
        state = State()
        parameter_names = set()
        for name, variable in self.function.parameters:
            state.variables[name] = variable
            parameter_names.add(name)
            if variable.kind == "handle" or name in PUBLIC_PARAMETERS or (self.function.name, name) in PUBLIC_INPUTS or self._public(name):
                state.values[name] = frozenset()
            elif name in self.model.secret_inputs.get(self.function.name, ()):
                state.values[name] = frozenset({SECRET})
            else:
                state.values[name] = frozenset({name})
        self.parameter_names = parameter_names
        self.local_names: set[str] = set()
        final = self._statement(self.function.body, state, top_level=True)
        if final is not None:
            self._function_exit(final, frozenset(), fallthrough=True)
        cleaned = set.intersection(*(set(state.cleaned) for state in self.exits)) if self.exits else set()
        outputs: dict[str, frozenset[str]] = {}
        for name, variable in self.function.parameters:
            if variable.kind in {"array", "pointer", "sponge"}:
                outputs[name] = frozenset().union(*(exit.values.get(name, frozenset()) for exit in self.exits)) if self.exits else frozenset()
        returned = frozenset().union(*self.exit_returns) if self.exit_returns else frozenset()
        self.summary = Summary(returned, outputs, set(self.written_parameters), cleaned & parameter_names)
        self.model.summaries[self.function.name] = self.summary
        sensitive = sorted(self.secret_lines)
        division_lines = {line for line, _ in self.division_operations}
        secret_division_lines = sorted({
            line for (line, _), operation in self.division_operations.items() if operation["dependencies"]
        })
        public_division_lines = sorted(division_lines - set(secret_division_lines))
        required_cleanups = [call for call in self.secure_zero_calls if call["required"]]
        return {
            "line": self.function.line,
            "end_line": self.function.end_line,
            "parameters": [name for name, _ in self.function.parameters],
            "summary": {
                "returned": sorted(self.summary.returned),
                "outputs": {name: sorted(value) for name, value in outputs.items()},
                "written": sorted(self.summary.written),
                "cleaned": sorted(self.summary.cleaned),
            },
            "local_dependencies": {name: sorted(value) for name, value in sorted(self.local_dependencies.items())},
            "secret_lines": sensitive,
            "controls": [dict(value) for _, value in sorted(self.controls.items())],
            "public_loops": list(self.public_loops.values()),
            "public_machine_lines": sorted(self.public_machine_lines),
            "public_memory_lines": sorted(self.public_memory_lines),
            "public_division_lines": public_division_lines,
            "secret_division_lines": secret_division_lines,
            "division_operations": list(self.division_operations.values()),
            "secure_zero_calls": self.secure_zero_calls,
            "required_cleanup_lines": [call["line"] for call in required_cleanups],
            "internal_calls": self.internal_calls,
            "return_expressions": self.return_expressions,
            "violations": self.violations,
        }

    def _function_exit(self, state: State, returned: frozenset[str], fallthrough: bool = False) -> None:
        if self.function.return_type.strip() not in {"void", "static void", "PyObject *", "static PyObject *"} and fallthrough and self.function.return_type.strip() != "void":
            if not self.function.return_type.strip().startswith("PyMODINIT_FUNC"):
                self._violation("missing_return", self.function.end_line, "non-void function can fall through")
        self._check_cleanup(state, self.function.end_line)
        self.exits.append(state.clone())
        self.exit_returns.append(returned)
        for name in self.local_names:
            self.local_dependencies.setdefault(name, set()).update(state.values.get(name, frozenset()))

    def _check_cleanup(self, state: State, line: int, leaving: set[str] | None = None) -> None:
        names = self.local_names if leaving is None else leaving
        for name in sorted(names):
            variable = state.variables.get(name)
            if variable is None or variable.static or variable.parameter or variable.kind not in {"array", "sponge"}:
                continue
            if state.values.get(name) and name not in state.cleaned and not self._public(name):
                self._violation("missing_secure_zero", line, f"secret local {name} is live without secure_zero on this exit")

    def _public(self, name: str) -> bool:
        return (self.function.name, name) in PUBLIC_ARRAYS

    def _violation(self, kind: str, line: int, detail: str) -> None:
        key = (kind, line, detail)
        if key not in self.violation_keys:
            self.violation_keys.add(key)
            self.violations.append(CModel._violation(kind, self.function.name, line, detail))

    def _note(self, tokens: list[Token], deps: frozenset[str]) -> None:
        if deps and tokens:
            self.secret_lines.update(range(tokens[0].line, tokens[-1].line + 1))

    def _condition(self, tokens: list[Token], state: State, construct: str) -> Value:
        value = self._eval(tokens, state)
        line = tokens[0].line if tokens else self.function.line
        expression = _tokens_text(tokens)
        allowed = self._condition_allowed(expression)
        self.controls[line] = {
            "line": line,
            "construct": construct,
            "expression": expression,
            "dependencies": sorted(value.deps),
            "public": not value.deps or allowed,
            "explicitly_allowed": allowed,
        }
        if value.deps and not allowed:
            self._violation("secret_condition", line, f"{construct} condition depends on {sorted(value.deps)}: {expression}")
        return value

    def _condition_allowed(self, expression: str) -> bool:
        compact = re.sub(r"\s+", "", expression)
        if self.function.name == "validate_native_bits" and compact in {"invalid!=0", "invalid!=0u", "0!=invalid", "0u!=invalid"}:
            return True
        if self.function.name in {"native_select", "native_finish"} and compact in {"match<0", "0>match"}:
            return True
        return False

    def _statement(self, tokens: list[Token], state: State, top_level: bool = False) -> State | None:
        if not tokens:
            return state
        index = 0
        current = state
        declared: set[str] = set()
        while index < len(tokens):
            if current is None:
                break
            token = tokens[index]
            if token.text == ";":
                index += 1
                continue
            if token.text == "{":
                end = _matching(tokens, index, "{", "}")
                current = self._statement(tokens[index + 1:end], current)
                index = end + 1
                continue
            if token.text == "if":
                opening = index + 1
                if opening >= len(tokens) or tokens[opening].text != "(":
                    self._violation("unsupported_syntax", token.line, "if without parenthesized condition")
                    return current
                close = _matching(tokens, opening)
                self._condition(tokens[opening + 1:close], current, "if")
                body_start = close + 1
                body_end = self._statement_end(tokens, body_start)
                then_state = self._statement(tokens[body_start:body_end], current.clone())
                index = body_end
                else_state = current.clone()
                if index < len(tokens) and tokens[index].text == "else":
                    else_start = index + 1
                    else_end = self._statement_end(tokens, else_start)
                    else_state = self._statement(tokens[else_start:else_end], current.clone())
                    index = else_end
                current = _join_states(item for item in (then_state, else_state) if item is not None)
                continue
            if token.text in {"while", "for", "switch"}:
                construct = token.text
                opening = index + 1
                if opening >= len(tokens) or tokens[opening].text != "(":
                    self._violation("unsupported_syntax", token.line, f"{construct} without parentheses")
                    return current
                close = _matching(tokens, opening)
                body_start = close + 1
                body_end = self._statement_end(tokens, body_start)
                body = tokens[body_start:body_end]
                if construct == "for":
                    parts = _split_for(tokens[opening + 1:close])
                    if parts is None:
                        self._violation("unsupported_for", token.line, _tokens_text(tokens[index:body_end]))
                        return current
                    init, condition, update = parts
                    if self._declaration(init):
                        current, names = self._declaration_statement(init, current)
                        declared.update(names)
                    else:
                        self._simple(init, current)
                    if not condition:
                        self._violation("unsupported_loop", token.line, "unbounded for loop is not modeled")
                    else:
                        current = self._loop(current, body, condition, update, "for")
                elif construct == "while":
                    condition = tokens[opening + 1:close]
                    current = self._loop(current, body, condition, [], "while")
                else:
                    self._condition(tokens[opening + 1:close], current, "switch")
                    self._violation("unsupported_switch_body", token.line, "switch/case fallthrough is not reliably modeled")
                    switched = self._statement(body, current.clone())
                    current = _join_states(item for item in (current, switched) if item is not None)
                if construct in {"for", "while"} and condition:
                    self._record_public_loop(condition, body, construct)
                index = body_end
                continue
            if token.text in {"do", "goto", "asm", "__asm", "__asm__", "continue", "break"}:
                end = self._statement_end(tokens, index)
                self._violation("unsupported_control_flow", token.line, _tokens_text(tokens[index:end]))
                index = end
                continue
            if token.text in {"case", "default"}:
                colon = self._find_top_level(tokens, index, ":")
                if colon is None:
                    self._violation("unsupported_switch_label", token.line, token.text)
                    return current
                index = colon + 1
                continue
            if token.text == "return":
                end = self._find_semicolon(tokens, index)
                if end is None:
                    self._violation("unsupported_syntax", token.line, "return without semicolon")
                    return current
                expression = tokens[index + 1:end]
                value = self._eval(expression, current)
                self.return_expressions.append({
                    "line": expression[0].line if expression else token.line,
                    "expression": _tokens_text(expression),
                    "dependencies": sorted(value.deps),
                })
                self._function_exit(current, value.deps)
                current = None
                index = end + 1
                continue
            if token.text in {"Py_BEGIN_ALLOW_THREADS", "Py_END_ALLOW_THREADS"}:
                index += 1
                continue
            end = self._find_semicolon(tokens, index)
            if end is None:
                self._violation("unsupported_syntax", token.line, _tokens_text(tokens[index:min(len(tokens), index + 12)]))
                return current
            statement = tokens[index:end]
            if self._declaration(statement):
                current, names = self._declaration_statement(statement, current)
                declared.update(names)
            else:
                self._simple(statement, current)
            index = end + 1
        if not top_level and current is not None and declared:
            self._check_cleanup(current, tokens[-1].line, declared)
            for name in declared:
                current.values.pop(name, None)
                current.buffers.pop(name, None)
                current.addresses.pop(name, None)
                current.buffer_sizes.pop(name, None)
                current.variables.pop(name, None)
                current.cleaned.discard(name)
                self.local_names.discard(name)
        return current

    def _record_public_loop(self, condition: list[Token], body: list[Token], construct: str) -> None:
        control = self.controls.get(condition[0].line)
        if not control or not control["public"] or not body:
            return
        key = (condition[0].line, body[0].line, body[-1].line, construct)
        constants = []
        for token in condition:
            if token.text in self.model.macro_values:
                constants.append(self.model.macro_values[token.text])
            elif re.fullmatch(r"(?:0[xX][0-9A-Fa-f]+|[0-9]+)[uUlL]*", token.text):
                constants.append(int(re.sub(r"[uUlL]+$", "", token.text), 0))
        self.public_loops[key] = {
            "condition_line": condition[0].line,
            "body_start": body[0].line,
            "body_end": body[-1].line,
            "construct": construct,
            "dependencies": control["dependencies"],
            "explicitly_allowed": control["explicitly_allowed"],
            "public_constants": sorted(set(constants)),
            "condition": control["expression"],
        }

    def _loop(self, state: State, body: list[Token], condition: list[Token], update: list[Token], construct: str) -> State:
        entry = state.clone()
        for iteration in range(64):
            self._condition(condition, entry, construct)
            outgoing = self._statement(body, entry.clone())
            if outgoing is not None:
                self._simple(update, outgoing)
            joined = _join_states(item for item in (state, outgoing) if item is not None)
            if joined is None:
                return state
            if joined.key() == entry.key():
                self.max_loop_iterations = max(self.max_loop_iterations, iteration + 1)
                return joined
            entry = joined
        self._violation("loop_fixpoint_limit", condition[0].line if condition else self.function.line, f"{construct} data-flow did not converge")
        return entry

    def _statement_end(self, tokens: list[Token], start: int) -> int:
        if start >= len(tokens):
            return start
        if tokens[start].text == "{":
            return _matching(tokens, start, "{", "}") + 1
        if tokens[start].text == "if":
            opening = start + 1
            close = _matching(tokens, opening)
            then_end = self._statement_end(tokens, close + 1)
            if then_end < len(tokens) and tokens[then_end].text == "else":
                return self._statement_end(tokens, then_end + 1)
            return then_end
        if tokens[start].text in {"for", "while", "switch"}:
            close = _matching(tokens, start + 1)
            return self._statement_end(tokens, close + 1)
        end = self._find_semicolon(tokens, start)
        return len(tokens) if end is None else end + 1

    def _find_semicolon(self, tokens: list[Token], start: int) -> int | None:
        depths = {"(": 0, "[": 0, "{": 0}
        pairs = {")": "(", "]": "[", "}": "{"}
        for index in range(start, len(tokens)):
            text = tokens[index].text
            if text in depths:
                depths[text] += 1
            elif text in pairs:
                if text == "}" and not any(depths.values()):
                    return None
                depths[pairs[text]] -= 1
            elif text == ";" and not any(depths.values()):
                return index
        return None

    def _find_top_level(self, tokens: list[Token], start: int, wanted: str) -> int | None:
        depths = {"(": 0, "[": 0, "{": 0}
        pairs = {")": "(", "]": "[", "}": "{"}
        for index in range(start, len(tokens)):
            text = tokens[index].text
            if text == wanted and not any(depths.values()):
                return index
            if text in depths:
                depths[text] += 1
            elif text in pairs:
                depths[pairs[text]] -= 1
        return None

    def _declaration(self, tokens: list[Token]) -> bool:
        if not tokens or tokens[0].text in {"return", "if", "for", "while", "switch", "sizeof"}:
            return False
        index = 0
        while index < len(tokens) and tokens[index].text in {"const", "volatile", "static", "extern", "register", "auto", "inline", "restrict"}:
            index += 1
        return index < len(tokens) and tokens[index].text in self.model.types

    def _declaration_statement(self, tokens: list[Token], state: State) -> tuple[State, set[str]]:
        names: set[str] = set()
        for declarator in _split(tokens):
            initial = self._find_top_level(declarator, 0, "=")
            left = declarator if initial is None else declarator[:initial]
            parsed = self.model._parse_declarator(left)
            if parsed is None:
                self._violation("unsupported_declaration", tokens[0].line, _tokens_text(declarator))
                continue
            name, variable = parsed
            state.variables[name] = variable
            state.values[name] = frozenset()
            state.buffers.pop(name, None)
            state.addresses[name] = frozenset()
            state.buffer_sizes.pop(name, None)
            state.cleaned.discard(name)
            self.local_names.add(name)
            names.add(name)
            dimensions = []
            depth = 0
            for index, token in enumerate(left):
                if token.text == "[":
                    depth += 1
                    start = index + 1
                elif token.text == "]" and depth:
                    dimensions.append(left[start:index])
                    depth -= 1
            for dimension in dimensions:
                deps = self._eval(dimension, state).deps
                if any(token.text in state.variables for token in dimension):
                    self._violation("unsupported_variable_array", dimension[0].line if dimension else tokens[0].line, f"variable-length array {name}")
                if deps:
                    self._violation("secret_array_bound", dimension[0].line, name)
            if initial is not None:
                right = declarator[initial + 1:]
                value = self._eval(right, state)
                self._assign(left, value, state, declaration=True, right=right)
        return state, names

    def _simple(self, tokens: list[Token], state: State) -> None:
        if not tokens:
            return
        assignment = self._assignment(tokens)
        if assignment is None:
            self._eval(tokens, state)
            return
        index, operator = assignment
        left = tokens[:index]
        right = tokens[index + 1:]
        if self._assignment(right) is not None:
            self._violation("unsupported_assignment", tokens[0].line, "chained assignment")
        if operator in {"/=", "%="}:
            self._record_division(left, right, operator, tokens[0].line, state)
        value = self._eval(right, state)
        if operator in COMPOUND_ASSIGNMENTS:
            old = self._eval(left, state)
            value = Value(value.deps | old.deps, value.buffer)
        self._assign(left, value, state, right=right, compound=operator in COMPOUND_ASSIGNMENTS)

    def _assignment(self, tokens: list[Token]) -> tuple[int, str] | None:
        depths = {"(": 0, "[": 0, "{": 0}
        pairs = {")": "(", "]": "[", "}": "{"}
        for index, token in enumerate(tokens):
            text = token.text
            if text in depths:
                depths[text] += 1
            elif text in pairs:
                depths[pairs[text]] -= 1
            elif text in ASSIGNMENTS and not any(depths.values()):
                return index, text
        return None

    def _division_left(self, tokens: list[Token], index: int) -> list[Token]:
        lower = {
            "+", "-", "||", "&&", "|", "^", "&", "==", "!=", "<", ">", "<=", ">=",
            "<<", ">>", ",", "?", ":", ";", *ASSIGNMENTS,
        }
        depth = 0
        start = 0
        for position in range(index - 1, -1, -1):
            text = tokens[position].text
            if text in {")", "]", "}"}:
                depth += 1
            elif text in {"(", "[", "{"}:
                if depth == 0:
                    start = position + 1
                    break
                depth -= 1
            elif depth == 0 and text in lower:
                start = position + 1
                break
        return tokens[start:index]

    def _division_right(self, tokens: list[Token], index: int) -> list[Token]:
        depth = 0
        seen = False
        end = len(tokens)
        for position in range(index + 1, len(tokens)):
            text = tokens[position].text
            if depth == 0 and seen and text in {
                "+", "-", "*", "/", "%", "||", "&&", "|", "^", "&", "==", "!=",
                "<", ">", "<=", ">=", "<<", ">>", ",", "?", ":", ";", *ASSIGNMENTS,
            }:
                end = position
                break
            if text in {"(", "[", "{"}:
                depth += 1
                seen = True
            elif text in {")", "]", "}"}:
                if depth == 0:
                    end = position
                    break
                depth -= 1
            elif text not in {"+", "-", "!", "~", "*", "&"} or seen:
                seen = True
        return tokens[index + 1:end]

    def _static_dependencies(self, tokens: list[Token], state: State) -> frozenset[str]:
        deps: set[str] = set()
        index = 0
        while index < len(tokens):
            token = tokens[index]
            text = token.text
            if text == "sizeof":
                if index + 1 < len(tokens) and tokens[index + 1].text == "(":
                    index = _matching(tokens, index + 1) + 1
                else:
                    index += 2
                continue
            if re.fullmatch(r"[A-Za-z_]\w*", text):
                if index + 1 < len(tokens) and tokens[index + 1].text == "(":
                    return frozenset({SECRET})
                if index > 0 and tokens[index - 1].text in {".", "->"}:
                    index += 1
                    continue
                if text in state.variables:
                    if not self._public(text) and not self._metadata_expression(tokens, index):
                        deps.update(state.values.get(text, frozenset()))
                elif text not in self.model.types and text not in self.model.macros and text not in self.model.globals and text not in self.model.functions:
                    deps.add(SECRET)
            index += 1
        return frozenset(deps)

    def _record_division(
        self,
        left: list[Token],
        right: list[Token],
        operator: str,
        line: int,
        state: State,
    ) -> None:
        expression = f"{_tokens_text(left)} {operator} {_tokens_text(right)}"
        dependencies = self._static_dependencies(left, state) | self._static_dependencies(right, state)
        self.division_operations.setdefault((line, expression), {
            "line": line,
            "expression": expression,
            "dependencies": sorted(dependencies),
            "public": not dependencies,
        })

    def _record_divisions(self, tokens: list[Token], state: State) -> None:
        for index, token in enumerate(tokens):
            if token.text not in {"/", "%"}:
                continue
            left = self._division_left(tokens, index)
            right = self._division_right(tokens, index)
            if left and right:
                self._record_division(left, right, token.text, token.line, state)

    def _strip_address_wrappers(self, tokens: list[Token]) -> list[Token]:
        tokens = _strip_outer(tokens)
        while tokens and tokens[0].text in {"const", "volatile"}:
            tokens = tokens[1:]
        while len(tokens) >= 2 and tokens[0].text == "(":
            end = _matching(tokens, 0)
            if not _is_cast(tokens[1:end], self.model.types):
                break
            tokens = _strip_outer(tokens[end + 1:])
        return tokens

    def _pointer_syntax(self, tokens: list[Token], state: State) -> bool:
        original = _strip_outer(tokens)
        if len(original) >= 2 and original[0].text == "(":
            end = _matching(original, 0)
            if _is_cast(original[1:end], self.model.types) and any(token.text == "*" for token in original[1:end]):
                return True
        tokens = self._strip_address_wrappers(original)
        if not tokens:
            return False
        if tokens[0].text == "&" or tokens[0].text in {"PyBytes_AS_STRING", "memcpy", "memset"}:
            return True
        if tokens[-1].text == "]":
            root = self._target(tokens)
            return bool(root and root.kind == "var" and state.variables.get(root.name, Variable()).kind == "array")
        if any(token.text in {".", "->"} for token in tokens):
            if tokens[-1].text in {"used", "squeezed"}:
                return False
            root = self._target(tokens)
            return bool(root and root.kind == "var" and state.variables.get(root.name, Variable()).kind in {"pointer", "array", "sponge"})
        target = self._target(tokens)
        if target and target.kind == "buffer":
            return True
        if target and target.kind == "var":
            variable = state.variables.get(target.name, Variable())
            return variable.pointer or variable.kind in {"pointer", "array", "sponge"}
        return False

    def _address_dependencies(self, tokens: list[Token], state: State) -> frozenset[str]:
        self._active_state = state
        tokens = _strip_outer(tokens)
        while tokens and tokens[0].text in {"const", "volatile"}:
            tokens = tokens[1:]
        if len(tokens) >= 2 and tokens[0].text == "(":
            end = _matching(tokens, 0)
            cast = tokens[1:end]
            if _is_cast(cast, self.model.types) and any(token.text == "*" for token in cast):
                inner = _strip_outer(tokens[end + 1:])
                dependencies = self._address_dependencies(inner, state)
                if not self._pointer_syntax(inner, state):
                    dependencies |= self._eval(inner, state).deps
                return dependencies
        tokens = self._strip_address_wrappers(tokens)
        if not tokens:
            return frozenset()
        if len(tokens) >= 2 and re.fullmatch(r"[A-Za-z_]\w*", tokens[0].text) and tokens[1].text == "(":
            end = _matching(tokens, 1)
            if end == len(tokens) - 1:
                name = tokens[0].text
                arguments = _split(tokens[2:end]) if tokens[2:end] else []
                if name == "PyBytes_AS_STRING" and arguments:
                    return self._address_dependencies(arguments[0], state)
                if name in {"memcpy", "memset"} and arguments:
                    return self._address_dependencies(arguments[0], state)
                if name in self.model.globals or name in self.model.macros:
                    return frozenset()
                return frozenset({SECRET})
        segments = [[]]
        depths = {"(": 0, "[": 0, "{": 0}
        pairs = {")": "(", "]": "[", "}": "{"}
        for index, token in enumerate(tokens):
            text = token.text
            binary = (
                text in {"+", "-"} and not any(depths.values()) and index > 0
                and (tokens[index - 1].text in {")", "]", "}"} or re.fullmatch(r"[A-Za-z_]\w*", tokens[index - 1].text) or tokens[index - 1].text[0].isdigit())
            )
            if binary:
                segments.append([])
            else:
                segments[-1].append(token)
                if text in depths:
                    depths[text] += 1
                elif text in pairs:
                    depths[pairs[text]] -= 1
        if len(segments) > 1:
            result: set[str] = set()
            for segment in segments:
                if self._pointer_syntax(segment, state):
                    result.update(self._address_dependencies(segment, state))
                else:
                    result.update(self._eval(segment, state).deps)
            return frozenset(result)
        if tokens[-1].text == "]":
            depth = 0
            opening = None
            for index in range(len(tokens) - 1, -1, -1):
                if tokens[index].text == "]":
                    depth += 1
                elif tokens[index].text == "[":
                    depth -= 1
                    if depth == 0:
                        opening = index
                        break
            if opening is not None:
                return self._address_dependencies(tokens[:opening], state) | self._eval(tokens[opening + 1:-1], state).deps
        member = next((index for index, token in enumerate(tokens) if token.text in {".", "->"}), None)
        if member is not None:
            return self._address_dependencies(tokens[:member], state)
        if tokens[0].text in {"&", "*"}:
            if tokens[0].text == "&":
                return frozenset()
            return self._address_dependencies(tokens[1:], state)
        target = self._target(tokens)
        if target and target.kind == "buffer":
            return state.addresses.get(target.name, frozenset())
        if target and target.kind == "global":
            return frozenset()
        if target and target.kind == "var":
            variable = state.variables.get(target.name, Variable())
            if variable.type_name == "PyObject" or variable.pointer or variable.kind in {"pointer", "array", "sponge", "handle"}:
                return state.addresses.get(target.name, frozenset())
            return state.values.get(target.name, frozenset())
        if all(token.text in self.model.macros or token.text[0].isdigit() for token in tokens if re.fullmatch(r"[A-Za-z_]\w*", token.text)):
            return frozenset()
        return frozenset({SECRET})

    def _memory_base(self, tokens: list[Token]) -> list[Token]:
        depth = 0
        operators = {
            "+", "-", "*", "/", "%", "||", "&&", "|", "^", "&", "==", "!=", "<", ">",
            "<=", ">=", "<<", ">>", ",", "?", ":", ";", *ASSIGNMENTS,
        }
        for index in range(len(tokens) - 1, -1, -1):
            text = tokens[index].text
            if text in {")", "]", "}"}:
                depth += 1
            elif text in {"(", "[", "{"}:
                depth -= 1
            elif depth == 0 and text in operators:
                return tokens[index + 1:]
        return tokens

    def _check_effective_address(self, tokens: list[Token], state: State, line: int, boundary: str) -> None:
        dependencies = self._address_dependencies(tokens, state)
        if dependencies:
            self._violation("secret_effective_address", line, f"{boundary} depends on {sorted(dependencies)}: {_tokens_text(tokens)}")

    def _eval(self, tokens: list[Token], state: State) -> Value:
        self._active_state = state
        tokens = _strip_outer(tokens)
        if not tokens:
            return Value()
        self._record_divisions(tokens, state)
        ternary = self._ternary(tokens)
        if ternary is not None:
            condition, left, right = ternary
            value = self._condition(condition, state, "ternary")
            return Value(value.deps | self._eval(left, state).deps | self._eval(right, state).deps)
        deps: set[str] = set()
        buffer: frozenset[str] | None = None
        size: SizeProof | None = None
        index = 0
        while index < len(tokens):
            token = tokens[index]
            text = token.text
            if text in ASSIGNMENTS:
                self._violation("unsupported_expression_assignment", token.line, _tokens_text(tokens))
                deps.update(self._eval(tokens[index + 1:], state).deps)
                break
            if text == "*" and (
                index == 0 or tokens[index - 1].text in {
                    "(", "[", "{", ",", "?", ":", "=", "+", "-", "*", "/", "%",
                    "&&", "||", "!", "~", "&", "|", "^",
                }
            ):
                operand_start = index + 1
                while operand_start < len(tokens) and tokens[operand_start].text == "(":
                    end = _matching(tokens, operand_start)
                    if not _is_cast(tokens[operand_start + 1:end], self.model.types):
                        break
                    operand_start = end + 1
                operand = self._division_right(tokens, operand_start - 1)
                operand = tokens[index + 1:operand_start] + operand
                if operand:
                    self._check_effective_address(operand, state, token.line, "dereference")
            if text == "sizeof":
                if index + 1 < len(tokens) and tokens[index + 1].text == "(":
                    index = _matching(tokens, index + 1) + 1
                elif index + 1 < len(tokens) and tokens[index + 1].text in {"*", "&", "+", "-", "!", "~"}:
                    index += 3
                else:
                    index += 2
                continue
            if text == "(":
                end = _matching(tokens, index)
                inside = tokens[index + 1:end]
                if not _is_cast(inside, self.model.types):
                    value = self._eval(inside, state)
                    deps.update(value.deps)
                    if value.buffer is not None:
                        buffer = value.buffer
                        size = value.size
                index = end + 1
                continue
            if text == "[":
                end = _matching(tokens, index, "[", "]")
                subscript = self._eval(tokens[index + 1:end], state)
                address = self._address_dependencies(self._memory_base(tokens[:index]), state) | subscript.deps
                if address:
                    self._violation("secret_effective_address", token.line, f"memory access depends on {sorted(address)}: {_tokens_text(tokens[:end + 1])}")
                if subscript.deps:
                    self._violation("secret_index", token.line, f"array subscript depends on {sorted(subscript.deps)}: {_tokens_text(tokens[index + 1:end])}")
                deps.update(subscript.deps)
                index = end + 1
                continue
            if text in {'"', "'"} or token.text[0].isdigit() or (token.text[0] in {'"', "'"}):
                index += 1
                continue
            if re.fullmatch(r"[A-Za-z_]\w*", text):
                if text in {"used", "squeezed"} and index > 0 and tokens[index - 1].text in {".", "->"}:
                    index += 1
                    continue
                if index > 0 and tokens[index - 1].text in {".", "->"}:
                    index += 1
                    continue
                if index + 1 < len(tokens) and tokens[index + 1].text == "(":
                    end = _matching(tokens, index + 1)
                    value = self._call(text, tokens[index + 2:end], state, token.line)
                    deps.update(value.deps)
                    if value.buffer is not None:
                        buffer = value.buffer
                        size = value.size
                    index = end + 1
                    continue
                if text in state.variables:
                    if not self._public(text) and not self._metadata_expression(tokens, index):
                        value = state.values.get(text, frozenset())
                        deps.update(value)
                        self._note([token], value)
                    if text in state.buffers and state.variables[text].kind == "handle":
                        buffer = state.buffers[text]
                elif text not in self.model.types and text not in self.model.macros and text not in self.model.globals and text not in self.model.functions and text not in PYTHON_HANDLE_APIS and text not in {"memcpy", "memset", "secure_zero", "PyBytes_AS_STRING", "PyBytes_FromStringAndSize", "PyObject_IsTrue"}:
                    self._violation("unknown_identifier", token.line, text)
                index += 1
                continue
            index += 1
        return Value(frozenset(deps), buffer, size)

    def _metadata_expression(self, tokens: list[Token], index: int) -> bool:
        return (
            index + 2 < len(tokens)
            and tokens[index + 1].text in {".", "->"}
            and tokens[index + 2].text in {"used", "squeezed"}
            and tokens[index].text in state_type_names(self)
        )

    def _ternary(self, tokens: list[Token]) -> tuple[list[Token], list[Token], list[Token]] | None:
        depths = {"(": 0, "[": 0, "{": 0}
        pairs = {")": "(", "]": "[", "}": "{"}
        question = None
        nested = 0
        for index, token in enumerate(tokens):
            text = token.text
            if text in depths:
                depths[text] += 1
            elif text in pairs:
                depths[pairs[text]] -= 1
            elif not any(depths.values()):
                if text == "?":
                    if question is None:
                        question = index
                    else:
                        nested += 1
                elif text == ":" and question is not None:
                    if nested:
                        nested -= 1
                    else:
                        return tokens[:question], tokens[question + 1:index], tokens[index + 1:]
        return None

    def _whole_zero_target(
        self,
        tokens: list[Token],
        target: Target | None,
        state: State,
    ) -> tuple[str, SizeProof | None, str]:
        expression = _tokens_text(tokens)
        if target is None:
            return "unknown", None, f"unknown target {expression!r}"
        tokens = _strip_outer(tokens)
        while len(tokens) >= 2 and tokens[0].text == "(":
            end = _matching(tokens, 0)
            if not _is_cast(tokens[1:end], self.model.types):
                break
            tokens = _strip_outer(tokens[end + 1:])
        if target.kind == "buffer":
            valid = (
                len(tokens) >= 4
                and tokens[0].text == "PyBytes_AS_STRING"
                and tokens[1].text == "("
                and _matching(tokens, 1) == len(tokens) - 1
                and _tokens_text(_strip_outer(tokens[2:-1])) == target.name
            )
            if valid:
                return "buffer", state.buffer_sizes.get(target.name), ""
            return "invalid", None, f"{expression} is not an exact PyBytes_AS_STRING({target.name}) buffer"
        if target.kind != "var":
            return "invalid", None, f"{expression} does not name a modeled local object"
        variable = state.variables.get(target.name)
        if variable is None:
            return "unknown", None, f"unknown target {expression!r}"
        texts = [token.text for token in tokens]
        form = "value" if texts == [target.name] else "address" if texts == ["&", target.name] else "dereference" if texts == ["*", target.name] else ""
        if variable.pointer:
            if variable.kind == "sponge" and form in {"value", "dereference"}:
                return "pointee", variable.size, ""
            return "invalid", variable.size, f"{expression} does not prove a complete pointed-to object; pointer arithmetic, pointer-object cleanup, fields, and subscripts are not accepted"
        if form in {"value", "address"}:
            return "object", variable.size, ""
        return "invalid", variable.size, f"{expression} is not the complete object {target.name}; pointer arithmetic, fields, and subscripts are not accepted"

    def _sizeof_length_proof(
        self,
        tokens: list[Token],
        target: Target,
        form: str,
        size: SizeProof,
    ) -> tuple[bool, str]:
        if len(tokens) >= 2 and tokens[1].text == "(" and _matching(tokens, 1) == len(tokens) - 1:
            operand = tokens[2:-1]
        else:
            operand = tokens[1:]
        operand = _strip_outer(operand)
        texts = [token.text for token in operand]
        object_form = ["*", target.name] if form == "pointee" else [target.name]
        if texts == object_form:
            return True, f"sizeof operand exactly matches the complete {form} object {target.name}"
        type_match = (
            size.whole_type
            and _is_cast(operand, self.model.types)
            and not any(token.text in {"*", "[", "]"} for token in operand)
            and next((token.text for token in reversed(operand) if token.text in self.model.types), "") == size.type_name
        )
        if type_match:
            return True, f"sizeof type {size.type_name} exactly matches the complete {form} object {target.name}"
        expected = f"sizeof(*{target.name})" if form == "pointee" else size.expression
        return False, f"{_tokens_text(tokens)} does not prove {expected} for {target.name}"

    def _cleanup_proof(
        self,
        target_tokens: list[Token],
        length_tokens: list[Token],
        target: Target | None,
        state: State,
    ) -> tuple[bool, dict[str, object], str]:
        target_expression = _tokens_text(target_tokens)
        length_expression = _tokens_text(length_tokens)
        form, size, target_error = self._whole_zero_target(target_tokens, target, state)
        evidence: dict[str, object] = {
            "passed": False,
            "target": target_expression,
            "target_form": form,
            "length": length_expression,
            "expected": size.expression if size else "unknown full-object size",
            "expected_bytes": size.byte_count if size else None,
            "length_bytes": None,
            "proof": "none",
            "detail": "",
        }
        if target is None:
            evidence["detail"] = target_error
            return False, evidence, "unknown_zero_target"
        if target_error:
            evidence["detail"] = target_error
            return False, evidence, "invalid_secure_zero_target"
        if not length_tokens:
            evidence["detail"] = "missing secure_zero length"
            return False, evidence, "invalid_secure_zero_length"
        if size is None:
            evidence["detail"] = f"no complete object size is known for {target_expression}"
            return False, evidence, "invalid_secure_zero_length"
        tokens = _strip_outer(length_tokens)
        if tokens and tokens[0].text == "sizeof":
            valid, detail = self._sizeof_length_proof(tokens, target, form, size)
            evidence["proof"] = "sizeof"
            evidence["detail"] = detail
            evidence["passed"] = valid
            return valid, evidence, "" if valid else "invalid_secure_zero_length"
        byte_count = _constant_integer(tokens, self.model.macro_values, self.model.type_byte_counts, self.model.types)
        evidence["length_bytes"] = byte_count
        evidence["proof"] = "integer-constant" if byte_count is not None else "none"
        if byte_count is None:
            evidence["detail"] = f"length {length_expression!r} is not a proven integer constant"
            return False, evidence, "invalid_secure_zero_length"
        if size.byte_count is None:
            evidence["detail"] = f"constant length {byte_count} cannot be compared with non-numeric {size.expression}"
            return False, evidence, "invalid_secure_zero_length"
        if byte_count <= 0 or byte_count != size.byte_count:
            evidence["detail"] = f"length {length_expression} covers {byte_count} bytes, but complete {target_expression} requires {size.byte_count} bytes via {size.expression}"
            return False, evidence, "invalid_secure_zero_length"
        evidence["passed"] = True
        evidence["detail"] = f"constant length {length_expression} covers all {byte_count} bytes of {target_expression} ({size.expression})"
        return True, evidence, ""

    def _call(self, name: str, tokens: list[Token], state: State, line: int) -> Value:
        arguments = _split(tokens) if tokens else []
        values = [self._eval(argument, state) for argument in arguments]
        deps = frozenset().union(*(value.deps for value in values)) if values else frozenset()
        if name == "PyObject_IsTrue":
            self._violation("forbidden_python_api", line, "PyObject_IsTrue is forbidden on native selection paths")
            return Value(frozenset({SECRET}))
        if name == "PyBytes_AS_STRING":
            target = self._target(arguments[0]) if arguments else None
            if target and target.kind == "var":
                return Value(state.buffers.get(target.name, frozenset()))
            return Value()
        if name == "PyBytes_FromStringAndSize":
            if arguments and _tokens_text(arguments[0]) != "NULL":
                self._check_effective_address(arguments[0], state, line, "PyBytes input address")
            if len(values) > 1 and values[1].deps:
                self._violation("secret_python_length", line, f"length depends on {sorted(values[1].deps)}")
            content = values[0].deps if values and arguments[0] and _tokens_text(arguments[0]) != "NULL" else frozenset()
            size = None
            if len(arguments) > 1:
                expression = _tokens_text(arguments[1])
                byte_count = _constant_integer(arguments[1], self.model.macro_values, self.model.type_byte_counts, self.model.types)
                size = SizeProof(f"PyBytes buffer length ({expression})", byte_count)
            return Value(frozenset(), content, size)
        if name in {"memcpy", "memset"}:
            if len(arguments) < 3:
                self._violation("invalid_memory_call", line, name)
                return Value(deps)
            self._check_effective_address(arguments[0], state, line, f"{name} destination")
            if name == "memcpy":
                self._check_effective_address(arguments[1], state, line, "memcpy source")
            if values[2].deps:
                self._violation("secret_memory_length", line, f"length depends on {sorted(values[2].deps)}")
            else:
                self.public_memory_lines.add(line)
            if name == "memcpy":
                content = values[1].deps if len(values) > 1 else frozenset()
            else:
                content = values[1].deps if len(values) > 1 else frozenset()
            self._write_target(arguments[0], Value(content), state, partial=True)
            return Value(values[0].deps)
        if name == "secure_zero":
            if len(arguments) != 2:
                self._violation("invalid_secure_zero", line, "secure_zero requires pointer and public length")
            if len(values) > 1 and values[1].deps:
                self._violation("secret_zero_length", line, f"length depends on {sorted(values[1].deps)}")
            else:
                self.public_machine_lines.add(line)
            target_tokens = arguments[0] if arguments else []
            length_tokens = arguments[1] if len(arguments) > 1 else []
            if target_tokens:
                self._check_effective_address(target_tokens, state, line, "secure_zero target")
            target = self._target(target_tokens) if target_tokens else None
            if len(arguments) == 2:
                complete, length_evidence, failure = self._cleanup_proof(target_tokens, length_tokens, target, state)
            else:
                complete = False
                failure = ""
                length_evidence = {
                    "passed": False,
                    "target": _tokens_text(target_tokens),
                    "length": _tokens_text(length_tokens),
                    "detail": "secure_zero requires exactly one target and one length",
                }
            required = False
            if complete and target and target.kind == "var":
                state.cleaned.add(target.name)
                required = bool(state.values.get(target.name)) and target.name in self.local_names and not self._public(target.name)
            self.secure_zero_calls.append({
                "line": line,
                "target": target.name if target else _tokens_text(target_tokens),
                "target_kind": target.kind if target else "unknown",
                "required": required,
                "complete": complete,
                "length": _tokens_text(length_tokens),
                "length_evidence": length_evidence,
            })
            if failure == "unknown_zero_target":
                self._violation(failure, line, _tokens_text(target_tokens))
            elif failure:
                self._violation(failure, line, str(length_evidence["detail"]))
            return Value()
        if name == "get_bytes":
            if len(arguments) < 2:
                self._violation("invalid_get_bytes", line, "missing arguments")
                return Value()
            if values[1].deps:
                self._violation("secret_python_length", line, f"expected length depends on {sorted(values[1].deps)}")
            self._check_effective_address(arguments[-1], state, line, "get_bytes output address")
            output = self._target(arguments[-1])
            object_target = self._target(arguments[0])
            classification = self.model.secret_inputs.get(self.function.name, {}).get(object_target.name if object_target else "")
            if classification is None:
                classification = API_SECRETS.get(self.function.name, {}).get(object_target.name if object_target else "")
            content = frozenset({classification}) if classification else frozenset()
            if output and output.kind == "var":
                self._write_target(arguments[-1], Value(content), state, partial=False)
            else:
                self._violation("unknown_get_bytes_output", line, _tokens_text(arguments[-1]))
            return Value()
        if name == "parse_match":
            if self.function.name in {"native_select", "native_finish"}:
                return Value(frozenset({"#match"}))
            return Value()
        if name in {"validate_native_bits", "validate_packed12"} and self.function.name.startswith("native_"):
            return Value()
        if name in PYTHON_HANDLE_APIS:
            if name in {"PyLong_Check", "PyLong_AsLong"} and self.function.name != "parse_match":
                self._violation("unapproved_python_boundary", line, f"{name} is only modeled in parse_match")
                return Value(frozenset({SECRET}))
            if name in {"Py_DECREF", "Py_XDECREF", "Py_INCREF", "Py_XINCREF"}:
                self.public_machine_lines.add(line)
            return Value()
        if name.startswith("Py"):
            self._violation("unknown_python_api", line, name)
            return Value(frozenset({SECRET}))
        if name not in self.model.functions:
            self._violation("unknown_internal_call", line, name)
            for argument in arguments:
                if self._pointer_syntax(argument, state):
                    self._check_effective_address(argument, state, line, f"{name} pointer argument")
                target = self._target(argument)
                if target and target.kind == "var" and state.variables.get(target.name, Variable()).kind in {"array", "pointer", "sponge"}:
                    self._write_target(argument, Value(frozenset({SECRET})), state, partial=True)
            return Value(frozenset({SECRET}))
        summary = self.model.summaries[name]
        targets = []
        for argument in arguments:
            target = self._target(argument)
            if target:
                targets.append(target.name)
        self.internal_calls.append({
            "line": line,
            "callee": name,
            "targets": targets,
            "dependencies": [sorted(value.deps) for value in values],
        })
        callee = self.model.functions[name]
        actual = {parameter: values[index].deps if index < len(values) else frozenset({SECRET}) for index, (parameter, _) in enumerate(callee.parameters)}
        if len(arguments) != len(callee.parameters):
            self._violation("internal_arity", line, f"{name} expects {len(callee.parameters)} arguments, got {len(arguments)}")
        for index, (parameter, variable) in enumerate(callee.parameters):
            if index < len(arguments) and variable.type_name != "PyObject" and (variable.pointer or variable.kind in {"array", "pointer", "sponge"}):
                self._check_effective_address(arguments[index], state, line, f"{name} parameter {parameter} address")
            if index < len(values) and (parameter in PUBLIC_PARAMETERS or (name, parameter) in PUBLIC_INPUTS) and values[index].deps:
                self._violation("public_boundary_violation", line, f"{name} parameter {parameter} requires public data, got {sorted(values[index].deps)}")
            if parameter not in summary.written or index >= len(arguments):
                continue
            instantiated = self._instantiate(summary.outputs.get(parameter, frozenset()), actual)
            self._write_target(arguments[index], Value(instantiated), state, partial=True)
            if parameter in summary.cleaned:
                target = self._target(arguments[index])
                if target and target.kind == "var":
                    state.cleaned.add(target.name)
        returned = self._instantiate(summary.returned, actual)
        return Value(returned)

    def _instantiate(self, deps: frozenset[str], actual: dict[str, frozenset[str]]) -> frozenset[str]:
        result: set[str] = set()
        for dependency in deps:
            result.update(actual.get(dependency, frozenset({dependency})))
        return frozenset(result)

    def _assign(
        self,
        left: list[Token],
        value: Value,
        state: State,
        declaration: bool = False,
        right: list[Token] | None = None,
        compound: bool = False,
    ) -> None:
        self._eval_indices(left, state)
        stripped_left = self._strip_address_wrappers(left)
        if any(token.text in {"[", "]", ".", "->"} for token in left) or stripped_left and stripped_left[0].text == "*":
            self._check_effective_address(left, state, left[0].line if left else self.function.line, "assignment target")
        target = self._target(left)
        if target is None or target.public_metadata:
            return
        if target.kind == "buffer":
            state.buffers[target.name] = value.deps if (self.function.name, target.name) not in PUBLIC_OUTPUT_BUFFERS else frozenset()
            return
        if target.kind == "global":
            if value.deps:
                self._violation("unsupported_global_secret_write", left[0].line, f"{target.name} receives {sorted(value.deps)}; global taint is not modeled")
            return
        variable = state.variables.get(target.name)
        if variable is None:
            self._violation("unknown_assignment_target", left[0].line, target.name)
            return
        if variable.type_name == "PyObject":
            if value.buffer is not None and value.size is not None:
                state.buffer_sizes[target.name] = value.size
            else:
                state.buffer_sizes.pop(target.name, None)
        if variable.kind == "handle":
            state.values[target.name] = frozenset()
            if value.buffer is not None:
                content = frozenset() if (self.function.name, target.name) in PUBLIC_OUTPUT_BUFFERS else value.buffer
                state.buffers[target.name] = content
            return
        deps = frozenset() if self._public(target.name) else value.deps
        marker = SECRET_WRITES.get((self.function.name, target.name))
        if marker:
            deps |= frozenset({marker})
        if target.partial or variable.kind in {"array", "sponge", "pointer"} or declaration and variable.kind in {"array", "sponge"}:
            deps |= state.values.get(target.name, frozenset())
        state.values[target.name] = deps
        pointer_object = declaration or [token.text for token in _strip_outer(left)] == [target.name]
        if variable.type_name != "PyObject" and variable.pointer and variable.kind in {"pointer", "sponge"} and pointer_object:
            address = self._address_dependencies(right, state) if right is not None else frozenset({SECRET})
            if compound:
                address |= state.addresses.get(target.name, frozenset())
            state.addresses[target.name] = address
        state.cleaned.discard(target.name)
        if target.name in self.parameter_names:
            self.written_parameters.add(target.name)
        self._note(left, deps)

    def _write_target(self, tokens: list[Token], value: Value, state: State, partial: bool) -> None:
        target = self._target(tokens)
        if target is None:
            self._violation("unknown_output_target", tokens[0].line if tokens else self.function.line, _tokens_text(tokens))
            return
        if target.kind == "buffer":
            content = frozenset() if (self.function.name, target.name) in PUBLIC_OUTPUT_BUFFERS else value.deps
            state.buffers[target.name] = state.buffers.get(target.name, frozenset()) | content
            return
        if target.kind == "global":
            if value.deps:
                self._violation("unsupported_global_secret_write", tokens[0].line, f"{target.name} receives {sorted(value.deps)}; global taint is not modeled")
            return
        if target.public_metadata:
            return
        variable = state.variables.get(target.name)
        if variable is None:
            self._violation("unknown_output_target", tokens[0].line, target.name)
            return
        deps = frozenset() if self._public(target.name) else value.deps
        if partial or variable.kind in {"array", "sponge", "pointer"}:
            deps |= state.values.get(target.name, frozenset())
        state.values[target.name] = deps
        state.cleaned.discard(target.name)
        if target.name in self.parameter_names:
            self.written_parameters.add(target.name)
        self._note(tokens, deps)

    def _eval_indices(self, tokens: list[Token], state: State) -> None:
        index = 0
        while index < len(tokens):
            if tokens[index].text == "[":
                end = _matching(tokens, index, "[", "]")
                value = self._eval(tokens[index + 1:end], state)
                if value.deps:
                    self._violation("secret_index", tokens[index].line, f"array subscript depends on {sorted(value.deps)}")
                index = end + 1
            else:
                index += 1

    def _target(self, tokens: list[Token]) -> Target | None:
        tokens = _strip_outer(tokens)
        while tokens and tokens[0].text in {"const", "volatile"}:
            tokens = tokens[1:]
        while len(tokens) >= 2 and tokens[0].text == "(" :
            end = _matching(tokens, 0)
            if _is_cast(tokens[1:end], self.model.types):
                tokens = tokens[end + 1:]
                tokens = _strip_outer(tokens)
            else:
                break
        while tokens and tokens[0].text in {"&", "*", "+", "-", "!", "~"}:
            tokens = tokens[1:]
            tokens = _strip_outer(tokens)
        if not tokens:
            return None
        if tokens[0].text == "PyBytes_AS_STRING" and len(tokens) > 1 and tokens[1].text == "(":
            end = _matching(tokens, 1)
            inner = self._target(tokens[2:end])
            if inner and inner.kind == "var":
                return Target("buffer", inner.name, True)
            return None
        if tokens[0].text in self.model.globals and tokens[0].text not in self.current_variables():
            return Target("global", tokens[0].text, True)
        root = next((token.text for token in tokens if token.text in self.current_variables()), None)
        if root is None:
            return None
        root_index = next(index for index, token in enumerate(tokens) if token.text == root)
        first_field = next(
            (tokens[index + 1].text for index in range(root_index + 1, len(tokens) - 1) if tokens[index].text in {".", "->"}),
            None,
        )
        public_metadata = first_field in {"used", "squeezed"}
        variable = self.current_variables()[root]
        partial = any(token.text in {"[", "]", ".", "->", "+", "-", "*"} for token in tokens[1:]) or variable.kind in {"array", "sponge", "pointer"}
        return Target("var", root, partial, public_metadata)

    def current_variables(self) -> dict[str, Variable]:
        if not hasattr(self, "_active_state"):
            return {}
        return self._active_state.variables

    def _active(self, state: State) -> None:
        self._active_state = state


def state_type_names(analyzer: FunctionAnalyzer) -> set[str]:
    return set(analyzer.current_variables())


def _split_for(tokens: list[Token]) -> tuple[list[Token], list[Token], list[Token]] | None:
    depths = {"(": 0, "[": 0, "{": 0}
    pairs = {")": "(", "]": "[", "}": "{"}
    positions = []
    for index, token in enumerate(tokens):
        text = token.text
        if text in depths:
            depths[text] += 1
        elif text in pairs:
            depths[pairs[text]] -= 1
        elif text == ";" and not any(depths.values()):
            positions.append(index)
    if len(positions) != 2:
        return None
    first, second = positions
    return tokens[:first], tokens[first + 1:second], tokens[second + 1:]


def analyze_source(
    source: str,
    module: str = "synthetic",
    secret_inputs: dict[str, tuple[str, ...]] | None = None,
    pointer_bits: int | None = None,
) -> dict[str, object]:
    model = CModel(source, module, secret_inputs, pointer_bits)
    try:
        return model.analyze()
    except (ValueError, IndexError) as error:
        violation = CModel._violation("unmodelable_c", "<translation-unit>", 0, str(error))
        return {"module": module, "passed": False, "functions": {}, "violations": [violation], "focused_checks": [], "public_reclassifications": model.public_reclassifications()}


def _atomic_json(path: Path, document: dict[str, object]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    descriptor, temporary_name = tempfile.mkstemp(prefix=f".{path.name}-", dir=path.parent)
    temporary = Path(temporary_name)
    try:
        with os.fdopen(descriptor, "w", encoding="utf-8", newline="\n") as stream:
            json.dump(document, stream, indent=2, ensure_ascii=False, allow_nan=False)
            stream.write("\n")
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, path)
    finally:
        temporary.unlink(missing_ok=True)


@dataclass(frozen=True)
class InlineFrame:
    function: str
    file: str | None
    line: int | None
    location: str


@dataclass
class Instruction:
    address: int
    mnemonic: str
    operands: str
    function: str
    raw: str
    file: str | None = None
    line: int | None = None
    call_file: str | None = None
    call_line: int | None = None
    frames: tuple[InlineFrame, ...] = ()


@dataclass
class Disassembly:
    instructions: list[Instruction]
    functions: dict[str, int]
    imports: set[str]
    architecture: str | None

    def resolve(self, name: str) -> int | None:
        if name in self.functions:
            return self.functions[name]
        matches = [address for symbol, address in self.functions.items() if symbol.startswith(name + ".")]
        return matches[0] if len(matches) == 1 else None


def _instruction_match(line: str) -> re.Match[str] | None:
    return re.match(r"^\s*([0-9A-Fa-f]+):\s+([A-Za-z][A-Za-z0-9.]*)\s*(.*?)\s*$", line)


def _parse_dumpbin(text: str) -> Disassembly:
    instructions: list[Instruction] = []
    functions: dict[str, int] = {}
    imports: set[str] = set()
    current = "<before-functions>"
    architecture = None
    for raw in text.splitlines():
        stripped = raw.strip()
        machine = re.match(r"^([0-9A-Fa-f]+) machine \(([^)]+)\)", stripped)
        if machine and architecture is None:
            architecture = f"{int(machine.group(1), 16):04x}:{machine.group(2)}"
        imported = re.match(r"^\s+[0-9A-Fa-f]+\s+([A-Za-z_]\w*)\s*$", raw)
        if imported:
            imports.add(imported.group(1))
        label = re.match(r"^([A-Za-z_.$?][\w.$?@]*):$", stripped)
        if label:
            current = label.group(1)
            continue
        match = _instruction_match(raw)
        if not match:
            continue
        address = int(match.group(1), 16)
        functions.setdefault(current, address)
        instruction = Instruction(address, match.group(2).lower(), match.group(3), current, raw)
        instructions.append(instruction)
        for operand in re.findall(r"__imp_([A-Za-z_]\w*)", instruction.operands):
            imports.add(operand)
    if not instructions:
        raise RuntimeError("dumpbin produced no parseable instructions")
    return Disassembly(instructions, functions, imports, architecture)


def _parse_objdump(text: str, symbols_text: str) -> Disassembly:
    instructions: list[Instruction] = []
    functions: dict[str, int] = {}
    imports: set[str] = set()
    current = "<before-functions>"
    pending_file = None
    pending_line = None
    architecture = None
    for raw in text.splitlines():
        stripped = raw.strip()
        if stripped.startswith("architecture:"):
            architecture = stripped.split(":", 1)[1].split(",", 1)[0].strip()
        source_line = re.match(r"^(.*?):(\d+)(?:\s+\(.*\))?$", stripped)
        if source_line and not _instruction_match(raw):
            pending_file = source_line.group(1)
            pending_line = int(source_line.group(2))
            continue
        label = re.match(r"^([0-9A-Fa-f]+)\s+<([^>]+)>:$", stripped)
        if label:
            current = label.group(2)
            functions.setdefault(current, int(label.group(1), 16))
            pending_file = None
            pending_line = None
            continue
        match = _instruction_match(raw)
        if not match:
            continue
        address = int(match.group(1), 16)
        functions.setdefault(current, address)
        instruction = Instruction(address, match.group(2).lower(), match.group(3), current, raw, pending_file, pending_line)
        instructions.append(instruction)
        for symbol in re.findall(r"<([^>@+]+)(?:@[^>]*)?>", instruction.operands):
            if symbol.startswith("Py"):
                imports.add(symbol)
    for raw in symbols_text.splitlines():
        if "*UND*" not in raw:
            continue
        fields = raw.split()
        if fields:
            imports.add(fields[-1].split("@", 1)[0])
    if not instructions:
        raise RuntimeError("objdump produced no parseable instructions")
    return Disassembly(instructions, functions, imports, architecture)


def _addr2line_location(text: str) -> tuple[str | None, int | None]:
    match = re.fullmatch(r"(.*):([0-9]+|\?)(?:\s+\(discriminator\s+[0-9]+\))?", text.strip())
    if not match:
        raise RuntimeError(f"cannot parse addr2line location: {text!r}")
    filename = match.group(1)
    line = match.group(2)
    if filename in {"", "??"} or line == "?" or int(line) == 0:
        return None, None
    return filename, int(line)


def _parse_addr2line(text: str, expected_addresses: Iterable[int]) -> dict[int, tuple[InlineFrame, ...]]:
    expected = list(expected_addresses)
    records: dict[int, tuple[InlineFrame, ...]] = {}
    address = None
    pending: list[InlineFrame] = []

    def finish() -> None:
        nonlocal address, pending
        if address is None:
            return
        if not pending or len(pending) % 2:
            raise RuntimeError(f"incomplete addr2line frame for {address:#x}")
        frames = tuple(
            InlineFrame(pending[index], *_addr2line_location(pending[index + 1]), pending[index + 1])
            for index in range(0, len(pending), 2)
        )
        records[address] = frames
        address = None
        pending = []

    for raw in text.splitlines():
        stripped = raw.strip()
        if not stripped:
            continue
        header = re.fullmatch(r"0x([0-9A-Fa-f]+)", stripped)
        if header:
            finish()
            address = int(header.group(1), 16)
            continue
        if address is None:
            raise RuntimeError(f"addr2line frame precedes its address: {stripped!r}")
        pending.append(stripped)
    finish()
    if len(records) != len(expected) or set(records) != set(expected):
        missing = sorted(set(expected) - set(records))
        unexpected = sorted(set(records) - set(expected))
        raise RuntimeError(f"addr2line address set mismatch: missing={missing}, unexpected={unexpected}")
    return records


def _apply_addr2line(
    disassembly: Disassembly,
    tool_path: Path,
    environment: dict[str, str],
    binary: Path,
    diagnostic_path: Path,
    initial_records: list[dict[str, object]],
    batch_size: int = 128,
) -> tuple[list[dict[str, object]], dict[str, object], dict[str, int]]:
    records = list(initial_records)
    addresses = sorted({instruction.address for instruction in disassembly.instructions})
    stats = {"addresses": len(addresses), "mapped": 0, "unmapped": 0, "inline_addresses": 0, "batches": 0}
    try:
        for start in range(0, len(addresses), batch_size):
            batch = addresses[start:start + batch_size]
            argv = [
                str(tool_path), "--addresses", "--functions", "--inlines", "--exe", str(binary),
                *(f"{address:#x}" for address in batch),
            ]
            record = _run_command(argv, environment, binary.parent)
            records.append(record)
            stats["batches"] += 1
            if record["returncode"]:
                raise RuntimeError(f"addr2line failed with {record['returncode']} for batch starting {batch[0]:#x}")
            mapped = _parse_addr2line(record["stdout"].decode("utf-8", "replace"), batch)
            for instruction in disassembly.instructions:
                if instruction.address not in mapped:
                    continue
                frames = mapped[instruction.address]
                instruction.frames = frames
                valid = [frame for frame in frames if frame.file and frame.line]
                if valid:
                    stats["mapped"] += 1
                    if len(frames) > 1:
                        stats["inline_addresses"] += 1
                    inner = frames[0]
                    if inner.file and inner.line:
                        instruction.file, instruction.line = inner.file, inner.line
                    outer = valid[-1]
                    instruction.call_file, instruction.call_line = outer.file, outer.line
                else:
                    stats["unmapped"] += 1
                    instruction.file = instruction.file if instruction.file else None
                    instruction.line = instruction.line if instruction.line else None
    except Exception:
        _save_tool_output(diagnostic_path, records)
        raise
    diagnostic = _save_tool_output(diagnostic_path, records)
    return records, diagnostic, stats


def _addr2line_tool(metadata: dict[str, object], objdump: Path, environment: dict[str, str]) -> Path:
    candidate = objdump.with_name(objdump.name.replace("objdump", "addr2line"))
    if candidate.is_file():
        return candidate.resolve()
    compiler = Path(str(metadata["compiler"]["path"]))
    prefix = compiler.name
    for suffix in ("gcc", "clang", "cc"):
        if prefix == suffix or prefix.endswith("-" + suffix):
            prefix = prefix[:-len(suffix)] + "addr2line"
            break
    else:
        prefix = "addr2line"
    search = str(compiler.parent) + os.pathsep + environment.get("PATH", "")
    located = shutil.which(prefix, path=search)
    if not located:
        raise RuntimeError(f"addr2line from the native toolchain is missing; tried {candidate} and {prefix}")
    return Path(located).resolve()


def _conditional(instruction: Instruction, platform: str) -> bool:
    mnemonic = instruction.mnemonic.lower()
    if platform.startswith("win-arm") or platform.endswith("aarch64"):
        return mnemonic.startswith("b.") or mnemonic in {"cbz", "cbnz", "tbz", "tbnz"}
    return (mnemonic.startswith("j") and mnemonic not in {"jmp", "jmpq"}) or mnemonic.startswith("loop") or mnemonic in {"jrcxz", "jecxz"}


def _branch_target(instruction: Instruction) -> int | None:
    direct = re.search(r"\b([0-9A-Fa-f]+)\s+<[^>]+>", instruction.operands)
    if direct:
        return int(direct.group(1), 16)
    addresses = re.findall(r"(?<![\w])([0-9A-Fa-f]{6,16})(?![\w])", instruction.operands)
    return int(addresses[-1], 16) if addresses else None


def _zero_store(instruction: Instruction, platform: str) -> bool:
    mnemonic = instruction.mnemonic.lower()
    operands = instruction.operands.replace(" ", "")
    if platform.startswith("win-arm") or platform.endswith("aarch64"):
        if mnemonic in {"str", "stur", "strb", "sturb", "strh", "sturh"}:
            return re.match(r"^\s*[wx]zr\s*,", instruction.operands) is not None
        if mnemonic == "stp":
            fields = [field.strip() for field in instruction.operands.split(",")]
            return len(fields) >= 3 and all(re.fullmatch(r"[wx]zr", field) for field in fields[:2]) and fields[2].startswith("[")
        return False
    if mnemonic.startswith("mov"):
        if platform.startswith("linux-"):
            return 0 in _att_immediates(instruction.operands) and "(" in operands
        return bool(re.search(r",0$", operands)) and "[" in operands
    return False


def _register_base(register: str) -> str | None:
    name = register.strip().lstrip("%").lower()
    groups = {
        "rax": {"rax", "eax", "ax", "al"}, "rbx": {"rbx", "ebx", "bx", "bl"},
        "rcx": {"rcx", "ecx", "cx", "cl"}, "rdx": {"rdx", "edx", "dx", "dl"},
        "rsi": {"rsi", "esi", "si", "sil"}, "rdi": {"rdi", "edi", "di", "dil"},
        "rbp": {"rbp", "ebp", "bp", "bpl"}, "rsp": {"rsp", "esp", "sp", "spl"},
    }
    for base, aliases in groups.items():
        if name in aliases:
            return base
    match = re.fullmatch(r"r(8|9|1[0-5])(?:[bwd])?", name)
    return "r" + match.group(1) if match else None


def _machine_control_flow(instruction: Instruction, platform: str) -> bool:
    mnemonic = instruction.mnemonic.lower()
    return (
        _conditional(instruction, platform)
        or mnemonic.startswith(("call", "j", "ret"))
        or mnemonic in {"b", "bl", "br", "blr", "ret", "eret"}
    )


def _zero_origin_path_valid(
    disassembly: Disassembly,
    origin: Instruction,
    store: Instruction,
    platform: str,
) -> bool:
    body = [item for item in disassembly.instructions if item.function == store.function]
    for item in body:
        if origin.address < item.address < store.address and _machine_control_flow(item, platform):
            return False
        if item.address >= store.address or item.function != store.function:
            continue
        if _conditional(item, platform) or item.mnemonic in {"b", "jmp", "jmpq"}:
            target = _branch_target(item)
            if target is not None and origin.address < target <= store.address:
                return False
    return True


def _aarch64_vector_register(value: str) -> str | None:
    match = re.fullmatch(
        r"([qdv])([12]?\d|3[01])(?:\.(?:8b|16b|4h|8h|2s|4s|1d|2d))?",
        value.strip(),
    )
    return f"v{match.group(2)}" if match else None


def _aarch64_vector_destinations(instruction: Instruction) -> set[str]:
    mnemonic = instruction.mnemonic.lower()
    if mnemonic.startswith("st") or mnemonic in {"cmp", "cmn", "tst", "cbz", "cbnz", "tbz", "tbnz"}:
        return set()
    prefix = instruction.operands.split("[", 1)[0]
    fields = prefix.split(",")
    destinations = fields[:2] if mnemonic in {"ldp", "ldnp"} else fields[:1]
    return {
        register
        for field in destinations
        for value in re.findall(r"[qdv](?:[12]?\d|3[01])(?:\.(?:8b|16b|4h|8h|2s|4s|1d|2d))?", field)
        if (register := _aarch64_vector_register(value)) is not None
    }


def _aarch64_vector_zero_store(disassembly: Disassembly, instruction: Instruction) -> tuple[bool, str]:
    mnemonic = instruction.mnemonic.lower()
    if mnemonic not in {"str", "stur", "stp"}:
        return False, "not-an-aarch64-vector-store"
    operands = instruction.operands.split("//", 1)[0].strip()
    register = r"[qd](?:[12]?\d|3[01])"
    address = r"\[[^\]]+\](?:\s*,\s*#-?(?:0[xX][0-9A-Fa-f]+|\d+))?"
    count = 2 if mnemonic == "stp" else 1
    match = re.fullmatch(r"\s*,\s*".join([register] * count + [address]), operands)
    if match is None:
        return False, "unparsed-aarch64-vector-store"
    sources = [_aarch64_vector_register(value) for value in operands.split("[", 1)[0].split(",") if value.strip()]
    if any(source is None for source in sources):
        return False, "not-a-vector-register-store"
    previous = [item for item in disassembly.instructions if item.function == instruction.function and item.address < instruction.address]
    origins = []
    for source in sources:
        origin = None
        for candidate in reversed(previous[-64:]):
            if candidate.mnemonic in {"b", "bl", "br", "blr", "ret", "eret"} or _conditional(candidate, "linux-aarch64"):
                return False, f"vector-zero-crosses-control-flow@{candidate.address:#x}"
            fields = [field.strip() for field in candidate.operands.split(",", 1)]
            if candidate.mnemonic == "movi" and len(fields) == 2 and _aarch64_vector_register(fields[0]) == source:
                if _att_immediates(fields[1]) != {0}:
                    return False, f"vector-source-is-not-zero@{candidate.address:#x}"
                origin = candidate
                break
            if source in _aarch64_vector_destinations(candidate):
                return False, f"vector-zero-overwritten@{candidate.address:#x}"
        if origin is None:
            return False, f"vector-zero-origin-not-found-for-{source}"
        if not _zero_origin_path_valid(disassembly, origin, instruction, "linux-aarch64"):
            return False, f"vector-zero-origin-is-branch-dependent-for-{source}"
        origins.append(f"{source}@{origin.address:#x}")
    return True, "aarch64-vector-zero-from-movi:" + ",".join(origins)


def _context_zero_store(disassembly: Disassembly, instruction: Instruction, platform: str) -> tuple[bool, str]:
    if _zero_store(instruction, platform):
        return True, "immediate-zero-store"
    if platform == "linux-aarch64":
        return _aarch64_vector_zero_store(disassembly, instruction)
    if not instruction.mnemonic.startswith("mov"):
        return False, "not-a-store"
    windows = platform in {"win-amd64", "win32", "win-arm64"}
    operands = [item.strip() for item in instruction.operands.split(",")]
    if len(operands) != 2:
        return False, "unparsed-store-operands"
    destination, source = (operands[0], operands[1]) if windows else (operands[1], operands[0])
    if ("[" not in destination and "(" not in destination) or not re.fullmatch(r"%?[A-Za-z][A-Za-z0-9]*", source):
        return False, "not-a-register-store"
    base = _register_base(source)
    if platform == "win32":
        callee_saved = {"rbx", "rbp", "rsi", "rdi"}
    elif platform == "win-amd64":
        callee_saved = {"rbx", "rbp", "rsi", "rdi", "r12", "r13", "r14", "r15"}
    else:
        callee_saved = {"rbx", "rbp", "r12", "r13", "r14", "r15"}
    if base not in callee_saved:
        return False, "register-is-not-callee-saved"
    for previous in reversed([item for item in disassembly.instructions if item.function == instruction.function and item.address < instruction.address]):
        if _machine_control_flow(previous, platform):
            return False, f"zero-register-crosses-control-flow@{previous.address:#x}"
        fields = [item.strip() for item in previous.operands.split(",")]
        if previous.mnemonic in {"xor", "pxor", "xorps", "xorpd"} and len(fields) == 2:
            left, right = (_register_base(fields[0]), _register_base(fields[1]))
            if left == base and right == base:
                if not _zero_origin_path_valid(disassembly, previous, instruction, platform):
                    return False, "zero-register-origin-is-branch-dependent"
                return True, f"zero-register-from-{previous.mnemonic}@{previous.address:#x}"
        if previous.mnemonic == "mov" and len(fields) == 2:
            destination_register = _register_base(fields[0] if windows else fields[1])
            source_value = fields[1] if windows else fields[0]
            if destination_register == base and source_value in {"0", "$0"}:
                if not _zero_origin_path_valid(disassembly, previous, instruction, platform):
                    return False, "zero-register-origin-is-branch-dependent"
                return True, f"zero-register-from-mov@{previous.address:#x}"
        destination = fields[0] if windows else fields[-1]
        if _register_base(destination) == base:
            return False, f"zero-register-overwritten@{previous.address:#x}"
    return False, "zero-register-origin-not-found"


def _call_target(instruction: Instruction, disassembly: Disassembly) -> tuple[int | None, str | None]:
    if not instruction.mnemonic.lower().startswith("call") and instruction.mnemonic.lower() not in {"bl", "b"}:
        return None, None
    symbolic = re.search(r"<([^>]+)>", instruction.operands)
    if symbolic:
        name = symbolic.group(1).split("@", 1)[0].split("+", 1)[0]
        return disassembly.resolve(name), name
    direct = re.search(r"\b([0-9A-Fa-f]{6,16})\b", instruction.operands)
    if direct:
        return int(direct.group(1), 16), None
    for name in disassembly.functions:
        if re.search(rf"(?<![\w$]){re.escape(name)}(?![\w$])", instruction.operands):
            return disassembly.functions[name], name
    return None, None


def _binary_header(path: Path, target: dict[str, object]) -> dict[str, object]:
    content = path.read_bytes()
    platform = str(target["platform"])
    if platform in {"win-amd64", "win32", "win-arm64"}:
        if len(content) < 0x40 or content[:2] != b"MZ":
            raise RuntimeError("loaded native artifact is not PE")
        offset = struct.unpack_from("<I", content, 0x3C)[0]
        if len(content) < offset + 26 or content[offset:offset + 4] != b"PE\0\0":
            raise RuntimeError("invalid PE header")
        machine = struct.unpack_from("<H", content, offset + 4)[0]
        magic = struct.unpack_from("<H", content, offset + 24)[0]
        expected_machine = {"win-amd64": 0x8664, "win32": 0x14C, "win-arm64": 0xAA64}[platform]
        expected_magic = 0x20B if target["pointer_bits"] == 64 else 0x10B
        if machine != expected_machine or magic != expected_magic:
            raise RuntimeError(f"PE machine/ABI mismatch: machine={machine:#x}, magic={magic:#x}")
        return {"format": "PE", "machine": machine, "optional_magic": magic}
    if platform.startswith("linux-"):
        if len(content) < 20 or content[:4] != b"\x7fELF":
            raise RuntimeError("loaded native artifact is not ELF")
        expected_class = 2 if target["pointer_bits"] == 64 else 1
        expected_data = 1 if target["byteorder"] == "little" else 2
        if content[4] != expected_class or content[5] != expected_data:
            raise RuntimeError("ELF class/endianness mismatch")
        byteorder = "little" if content[5] == 1 else "big"
        kind = int.from_bytes(content[16:18], byteorder)
        machine = int.from_bytes(content[18:20], byteorder)
        expected_machine = {"linux-x86_64": 62, "linux-aarch64": 183}[platform]
        if kind != 3 or machine != expected_machine:
            raise RuntimeError(f"ELF machine/ABI mismatch: type={kind}, machine={machine}")
        return {"format": "ELF", "machine": machine, "type": kind}
    raise RuntimeError(f"unsupported target platform: {platform}")


class _LineW64(ctypes.Structure):
    _fields_ = [
        ("SizeOfStruct", ctypes.c_uint32),
        ("Key", ctypes.c_void_p),
        ("LineNumber", ctypes.c_uint32),
        ("FileName", ctypes.c_wchar_p),
        ("Address", ctypes.c_uint64),
    ]


class DbgHelpMapper:
    def __init__(self, binary: Path, pdb: Path):
        if os.name != "nt":
            raise RuntimeError("DbgHelp line mapping is only available on Windows")
        self.handle = None
        self.base = 0
        self.initialized = False
        self.dbghelp = ctypes.WinDLL("dbghelp")
        self.kernel32 = ctypes.WinDLL("kernel32")
        self.kernel32.GetCurrentProcess.restype = ctypes.c_void_p
        self.handle = self.kernel32.GetCurrentProcess()
        self.dbghelp.SymSetOptions.argtypes = [ctypes.c_uint32]
        self.dbghelp.SymSetOptions(0x10 | 0x800 | 0x40000)
        self.dbghelp.SymInitializeW.argtypes = [ctypes.c_void_p, ctypes.c_wchar_p, ctypes.c_int]
        self.dbghelp.SymInitializeW.restype = ctypes.c_int
        self.dbghelp.SymLoadModuleExW.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_wchar_p, ctypes.c_wchar_p, ctypes.c_uint64, ctypes.c_uint32, ctypes.c_void_p, ctypes.c_uint32]
        self.dbghelp.SymLoadModuleExW.restype = ctypes.c_uint64
        self.dbghelp.SymGetLineFromAddrW64.argtypes = [ctypes.c_void_p, ctypes.c_uint64, ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(_LineW64)]
        self.dbghelp.SymGetLineFromAddrW64.restype = ctypes.c_int
        self.dbghelp.SymGetLineFromInlineContextW.argtypes = [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint32, ctypes.c_uint64, ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(_LineW64)]
        self.dbghelp.SymGetLineFromInlineContextW.restype = ctypes.c_int
        self.dbghelp.SymUnloadModule64.argtypes = [ctypes.c_void_p, ctypes.c_uint64]
        self.dbghelp.SymCleanup.argtypes = [ctypes.c_void_p]
        if not self.dbghelp.SymInitializeW(self.handle, str(pdb.parent), False):
            raise RuntimeError(f"SymInitializeW failed with Win32 error {ctypes.GetLastError()}")
        self.initialized = True
        self.base = self.dbghelp.SymLoadModuleExW(self.handle, None, str(binary), None, 0, 0, None, 0)
        if not self.base:
            error = ctypes.GetLastError()
            self.close()
            raise RuntimeError(f"SymLoadModuleExW failed with Win32 error {error}")

    def line(self, address: int) -> tuple[str, int] | None:
        info = _LineW64()
        info.SizeOfStruct = ctypes.sizeof(_LineW64)
        displacement = ctypes.c_uint32()
        if not self.dbghelp.SymGetLineFromAddrW64(self.handle, address, ctypes.byref(displacement), ctypes.byref(info)):
            return None
        if not info.FileName or not info.LineNumber:
            return None
        return info.FileName, int(info.LineNumber)

    def inline_line(self, address: int) -> tuple[str, int] | None:
        info = _LineW64()
        info.SizeOfStruct = ctypes.sizeof(_LineW64)
        displacement = ctypes.c_uint32()
        if not self.dbghelp.SymGetLineFromInlineContextW(self.handle, address, 0, self.base, ctypes.byref(displacement), ctypes.byref(info)):
            return None
        if not info.FileName or not info.LineNumber:
            return None
        return info.FileName, int(info.LineNumber)

    def close(self) -> None:
        if self.handle is None:
            return
        if self.base:
            self.dbghelp.SymUnloadModule64(self.handle, self.base)
            self.base = 0
        if self.initialized:
            self.dbghelp.SymCleanup(self.handle)
            self.initialized = False
        self.handle = None


def _run_command(argv: list[str], environment: dict[str, str], cwd: Path, timeout: int = 180) -> dict[str, object]:
    completed = subprocess.run(argv, env=environment, cwd=cwd, capture_output=True, timeout=timeout)
    return {
        "argv": argv,
        "cwd": str(cwd),
        "returncode": completed.returncode,
        "stdout": completed.stdout,
        "stderr": completed.stderr,
    }


def _json_command(record: dict[str, object]) -> dict[str, object]:
    return {
        "argv": record["argv"],
        "cwd": record["cwd"],
        "returncode": record["returncode"],
        "stdout_sha256": sha256(record["stdout"]),
        "stderr_sha256": sha256(record["stderr"]),
        "stdout": record["stdout"].decode("utf-8", "replace"),
        "stderr": record["stderr"].decode("utf-8", "replace"),
    }


def _save_tool_output(path: Path, records: list[dict[str, object]]) -> dict[str, object]:
    content = bytearray()
    for record in records:
        content.extend(f"argv: {json.dumps(record['argv'], ensure_ascii=False)}\n".encode("utf-8"))
        content.extend(f"cwd: {record['cwd']}\nreturncode: {record['returncode']}\nstdout:\n".encode("utf-8"))
        content.extend(record["stdout"])
        content.extend(b"\nstderr:\n")
        content.extend(record["stderr"])
        content.extend(b"\n")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(content)
    return {"path": str(path), "sha256": sha256(bytes(content)), "bytes": len(content)}


def _decode_record(record: dict[str, object]) -> str:
    return record["stdout"].decode("utf-8", "replace") + "\n" + record["stderr"].decode("utf-8", "replace")


def _msvc_tool(metadata: dict[str, object], archive: Path) -> tuple[Path, dict[str, str]]:
    if str(ROOT) not in sys.path:
        sys.path.append(str(ROOT))
    from scripts import build_native

    sys.path[:] = [str(archive)] + [entry for entry in sys.path if entry not in {str(archive), str(ROOT / "src")}]
    target = metadata["target"]
    environment = build_native._vs_environment(target)
    compiler = Path(str(metadata["compiler"]["path"]))
    if not compiler.is_absolute():
        located = shutil.which(str(compiler), path=build_native._path(environment))
        if not located:
            raise RuntimeError("manifest MSVC compiler cannot be resolved")
        compiler = Path(located)
    dumpbin = compiler.parent / ("dumpbin.exe" if os.name == "nt" else "dumpbin")
    if not dumpbin.is_file():
        raise RuntimeError(f"dumpbin from the manifest compiler toolchain is missing: {dumpbin}")
    return dumpbin.resolve(), environment


def _objdump_tool(metadata: dict[str, object]) -> tuple[Path, dict[str, str]]:
    environment = os.environ.copy()
    compiler = Path(str(metadata["compiler"]["path"]))
    prefix = compiler.name
    for suffix in ("gcc", "clang", "cc"):
        if prefix == suffix or prefix.endswith("-" + suffix):
            prefix = prefix[:-len(suffix)] + "objdump"
            break
    else:
        prefix = "objdump"
    search = str(compiler.parent) + os.pathsep + environment.get("PATH", "")
    located = shutil.which(prefix, path=search) or shutil.which("objdump", path=environment.get("PATH"))
    if not located:
        raise RuntimeError("objdump is required for Linux native audit")
    return Path(located).resolve(), environment


def _validate_pdb(metadata: dict[str, object], release_directory: Path) -> Path:
    module = str(metadata["module"])
    records = metadata.get("debug_symbols", [])
    candidates = [item for item in records if item.get("filename") == f"{module}.pdb"]
    if len(candidates) != 1:
        raise RuntimeError(f"manifest does not bind exactly one {module}.pdb")
    record = candidates[0]
    pdb = release_directory / f"{module}.pdb"
    if not pdb.is_file():
        raise RuntimeError(f"required release PDB is missing: {pdb}")
    actual = sha256(pdb.read_bytes())
    if actual != record.get("sha256"):
        raise RuntimeError(f"PDB hash mismatch: expected {record.get('sha256')}, got {actual}")
    return pdb.resolve()


def _machine_violation(kind: str, detail: str, function: str | None = None, line: int | None = None, address: int | None = None) -> dict[str, object]:
    result: dict[str, object] = {"kind": kind, "detail": detail}
    if function is not None:
        result["function"] = function
    if line is not None:
        result["line"] = line
    if address is not None:
        result["address"] = f"{address:#x}"
    return result


DIVISION_HELPERS = {
    "__aeabi_idiv", "__aeabi_uidiv", "__aeabi_idivmod", "__aeabi_uidivmod",
    "__aeabi_ldivmod", "__aeabi_uldivmod", "__divsi3", "__udivsi3", "__divdi3",
    "__udivdi3", "__divti3", "__udivti3", "__modsi3", "__umodsi3", "__moddi3",
    "__umoddi3", "__modti3", "__umodti3", "__divmodsi4", "__udivmodsi4",
    "__divmoddi4", "__udivmoddi4", "_alldiv", "_aulldiv", "_allrem", "_aullrem",
    "_alldvrm", "_aulldvrm", "__alldiv", "__aulldiv", "__allrem", "__aullrem",
    "__alldvrm", "__aulldvrm",
}


def _division_helper(instruction: Instruction, disassembly: Disassembly) -> str | None:
    _, symbol = _call_target(instruction, disassembly)
    if symbol and symbol.lower() in DIVISION_HELPERS:
        return symbol
    return None


def _division_instruction(instruction: Instruction) -> bool:
    mnemonic = instruction.mnemonic.lower()
    return mnemonic in {"udiv", "sdiv"} or re.fullmatch(r"(?:i?div)[bwlq]?", mnemonic) is not None


def _audit_divisions(
    disassembly: Disassembly,
    functions: dict[str, object],
    sensitive_functions: set[str],
    source_name: str,
    platform: str,
) -> tuple[list[dict[str, object]], list[dict[str, object]]]:
    secret_lines = {line for report in functions.values() for line in report.get("secret_lines", [])}
    public_lines = {line for report in functions.values() for line in report.get("public_division_lines", [])}
    secret_division_lines = {line for report in functions.values() for line in report.get("secret_division_lines", [])}
    evidence: list[dict[str, object]] = []
    violations: list[dict[str, object]] = []
    for instruction in disassembly.instructions:
        outer = next((name for name in sensitive_functions if instruction.function == name or instruction.function.startswith(name + ".")), None)
        framed = next((frame.function for frame in instruction.frames if frame.function in sensitive_functions), None)
        canonical = framed or outer
        if canonical is None:
            continue
        direct = _division_instruction(instruction)
        helper = _division_helper(instruction, disassembly)
        if not direct and helper is None:
            continue
        mapped = []
        for filename, line, _ in _instruction_locations(instruction):
            if _same_source(filename, source_name) and line and line not in mapped:
                mapped.append(line)
        primary = instruction.line if _same_source(instruction.file, source_name) and instruction.line else (mapped[0] if mapped else None)
        secret_mapped = any(line in secret_lines or line in secret_division_lines for line in mapped)
        explicit_public = (
            primary in public_lines
            and primary not in secret_division_lines
            and all(line == primary or line not in secret_lines | secret_division_lines for line in mapped)
        )
        passed = bool(mapped) and explicit_public
        kind = "helper" if helper is not None else "instruction"
        evidence.append({
            "function": canonical,
            "address": f"{instruction.address:#x}",
            "kind": kind,
            "mnemonic": instruction.mnemonic,
            "helper": helper,
            "mapped_lines": mapped,
            "primary_line": primary,
            "secret_mapped": secret_mapped,
            "explicit_public_exception": explicit_public,
            "passed": passed,
        })
        if not passed:
            violation_kind = "machine_secret_division" if secret_mapped else "unclassified_machine_division"
            detail = f"{kind} requires an exact non-propagating public division exception: {instruction.raw}"
            violations.append(_machine_violation(violation_kind, detail, canonical, primary, instruction.address))
    return evidence, violations


def _brief_command(record: dict[str, object]) -> dict[str, object]:
    return {
        "argv": record["argv"],
        "cwd": record["cwd"],
        "returncode": record["returncode"],
        "stdout_sha256": sha256(record["stdout"]),
        "stderr_sha256": sha256(record["stderr"]),
    }


def _function_instructions(disassembly: Disassembly, name: str) -> list[Instruction]:
    return [item for item in disassembly.instructions if item.function == name or item.function.startswith(name + ".")]


def _same_source(filename: str | None, source_name: str) -> bool:
    return bool(filename and Path(filename).name.lower() == source_name)


def _bind_windows_function_ranges(
    disassembly: Disassembly,
    functions: dict[str, object],
    source_name: str,
) -> None:
    for instruction in disassembly.instructions:
        if not _same_source(instruction.call_file, source_name) or instruction.call_line is None:
            continue
        owners = [
            name
            for name, report in functions.items()
            if report["line"] <= instruction.call_line <= report["end_line"]
        ]
        if len(owners) != 1:
            continue
        name = owners[0]
        instruction.function = name
        disassembly.functions[name] = min(disassembly.functions.get(name, instruction.address), instruction.address)


def _instruction_locations(instruction: Instruction) -> list[tuple[str | None, int | None, str]]:
    locations = [(frame.file, frame.line, frame.function) for frame in instruction.frames]
    locations.extend([(instruction.file, instruction.line, instruction.function), (instruction.call_file, instruction.call_line, instruction.function)])
    return locations


def _inline_instructions(
    disassembly: Disassembly,
    name: str,
    source_name: str,
    report: dict[str, object] | None = None,
    explicit_frames: bool = False,
) -> list[Instruction]:
    result = []
    for instruction in disassembly.instructions:
        frame_match = any(
            frame.function == name and _same_source(frame.file, source_name)
            for frame in instruction.frames
        )
        range_match = bool(
            report and _same_source(instruction.file, source_name) and instruction.line
            and report["line"] <= instruction.line <= report["end_line"]
        )
        if explicit_frames and not frame_match:
            continue
        if frame_match or range_match:
            result.append(instruction)
    return result


def _has_caller_frame(instruction: Instruction, caller: str, call_line: int, source_name: str) -> bool:
    return any(
        index > 0 and frame.function == caller and frame.line == call_line and _same_source(frame.file, source_name)
        for index, frame in enumerate(instruction.frames)
    )


def _inline_zero_method(
    disassembly: Disassembly,
    instruction: Instruction,
    caller: str,
    call_line: int,
    functions: dict[str, object],
    source_name: str,
    platform: str,
) -> str | None:
    zero, method = _context_zero_store(disassembly, instruction, platform)
    if not zero:
        return None
    secure_zero = functions.get("secure_zero")
    if not secure_zero or len(instruction.frames) < 2:
        return None
    callee = any(
        frame.function == "secure_zero" and _same_source(frame.file, source_name)
        and frame.line and secure_zero["line"] <= frame.line <= secure_zero["end_line"]
        for frame in instruction.frames
    )
    if not callee or not _has_caller_frame(instruction, caller, call_line, source_name):
        return None
    callee_lines = [frame.line for frame in instruction.frames if frame.function == "secure_zero" and frame.line]
    return f"{method};secure_zero-lines={callee_lines};caller={caller}@{call_line}"


def _critical_inline_coverage(
    addresses: list[Instruction],
    caller: str,
    call_line: int,
    callee: str,
    functions: dict[str, object],
    source_name: str,
) -> tuple[list[int], list[int]]:
    report = functions.get(callee)
    if not report:
        return [], []
    lines = set()
    for instruction in addresses:
        if not _has_caller_frame(instruction, caller, call_line, source_name):
            continue
        for frame in instruction.frames:
            if (
                frame.function == callee and _same_source(frame.file, source_name)
                and frame.line and report["line"] <= frame.line <= report["end_line"]
            ):
                lines.add(frame.line)
    secret_coverage = sorted(lines & set(report["secret_lines"]))
    return sorted(lines), secret_coverage


def _att_immediates(operands: str) -> set[int]:
    result = set()
    instruction_operands = operands.split("//", 1)[0]
    for text in re.findall(r"[#$](-?(?:0[xX][0-9A-Fa-f]+|[0-9]+))", instruction_operands):
        result.add(int(text, 0))
    return result


def _att_destination_register(instruction: Instruction) -> str | None:
    fields = [item.strip() for item in instruction.operands.split(",")]
    return fields[-1].lstrip("%") if fields else None


def _writes_rax(instruction: Instruction) -> bool:
    if instruction.mnemonic in {"cmp", "test"}:
        return False
    if instruction.mnemonic.startswith("call"):
        return True
    return _register_base(_att_destination_register(instruction) or "") == "rax"


def _matching_prior_call(
    instructions: list[Instruction],
    index: int,
    end: int,
    disassembly: Disassembly,
) -> Instruction | None:
    for position in range(index - 1, end - 1, -1):
        instruction = instructions[position]
        if not instruction.mnemonic.startswith("call"):
            continue
        _, symbol = _call_target(instruction, disassembly)
        if symbol in {"parse_match", "PyLong_AsLong"}:
            return instruction if not any(_writes_rax(item) for item in instructions[position + 1:index]) else None
    return None


def _mask_source_bracket(
    disassembly: Disassembly,
    instruction: Instruction,
    caller: str,
    call_line: int,
    source_name: str,
) -> dict[str, object] | None:
    instructions = _function_instructions(disassembly, caller)
    position = next((index for index, item in enumerate(instructions) if item.address == instruction.address), None)
    if position is None:
        return None
    previous = None
    following = None
    for candidate in reversed(instructions[:position]):
        lines = [line for filename, line, _ in _instruction_locations(candidate) if _same_source(filename, source_name) and line]
        if lines:
            previous = (candidate, min(lines))
            break
    for candidate in instructions[position + 1:]:
        lines = [line for filename, line, _ in _instruction_locations(candidate) if _same_source(filename, source_name) and line]
        if lines and (previous is None or max(lines) > previous[1]):
            following = (candidate, max(lines))
            break
    if not previous or not following:
        return None
    previous_instruction, previous_line = previous
    following_instruction, following_line = following
    if not (previous_line <= call_line <= following_line and previous_line < following_line):
        return None
    return {
        "kind": "caller-line-bracket",
        "previous_address": f"{previous_instruction.address:#x}",
        "previous_line": previous_line,
        "following_address": f"{following_instruction.address:#x}",
        "following_line": following_line,
    }


def _mask_arithmetic_proof(
    disassembly: Disassembly,
    instruction: Instruction,
    index: int,
    caller: str,
    call_line: int,
    source_name: str,
    platform: str,
) -> dict[str, object] | None:
    if platform != "linux-x86_64" or instruction.function != caller:
        return None
    locations = [line for filename, line, _ in _instruction_locations(instruction) if _same_source(filename, source_name) and line]
    source_mapping = None
    if locations and all(call_line < line <= call_line + 4 for line in locations):
        source_mapping = {"kind": "nearby-caller-line", "lines": locations}
    else:
        source_mapping = _mask_source_bracket(disassembly, instruction, caller, call_line, source_name)
    if source_mapping is None:
        return None
    instructions = _function_instructions(disassembly, caller)
    position = next((offset for offset, item in enumerate(instructions) if item.address == instruction.address), None)
    if position is None:
        return None
    if instruction.mnemonic == "neg" and _register_base(instruction.operands) == "rax":
        call = _matching_prior_call(instructions, position, max(0, position - 32), disassembly)
        if call:
            return {
                "pattern": "scalar-neg-from-match-return",
                "source_mapping": source_mapping,
                "operation_address": f"{instruction.address:#x}",
                "match_call_address": f"{call.address:#x}",
            }
        return None
    if instruction.mnemonic != "psubd":
        return None
    operands = [item.strip().lstrip("%") for item in instruction.operands.split(",")]
    if len(operands) != 2 or not operands[0].startswith("xmm") or not operands[1].startswith("xmm"):
        return None
    source_register, destination_register = operands
    zero_index = None
    for offset in range(position - 1, max(-1, position - 17), -1):
        candidate = instructions[offset]
        if candidate.mnemonic == "pxor":
            fields = [item.strip().lstrip("%") for item in candidate.operands.split(",")]
            if fields == [destination_register, destination_register] and not any(
                _att_destination_register(item) == destination_register for item in instructions[offset + 1:position]
            ):
                zero_index = offset
            break
        if _att_destination_register(candidate) == destination_register:
            break
    if zero_index is None:
        return None
    for offset in range(zero_index - 1, max(-1, zero_index - 32), -1):
        broadcast = instructions[offset]
        fields = [item.strip() for item in broadcast.operands.split(",")]
        if broadcast.mnemonic != "pshufd" or len(fields) != 3:
            continue
        immediate, source, destination = fields
        if destination.lstrip("%") != source_register or _att_destination_register(broadcast) != source_register:
            continue
        if any(_att_destination_register(item) == source_register for item in instructions[offset + 1:position]):
            continue
        try:
            if int(immediate.lstrip("$"), 0) not in {0x00, 0x50, 0x55, 0xAA, 0xFF}:
                continue
        except ValueError:
            continue
        load_index = None
        for load in range(offset - 1, max(-1, offset - 12), -1):
            candidate = instructions[load]
            load_fields = [item.strip().lstrip("%") for item in candidate.operands.split(",")]
            if candidate.mnemonic == "movd" and load_fields == ["eax", source.lstrip("%")]:
                load_index = load
                break
        if load_index is None:
            continue
        call = _matching_prior_call(instructions, load_index, max(0, load_index - 32), disassembly)
        if call:
            return {
                "pattern": "simd-zero-minus-broadcast-match",
                "source_mapping": source_mapping,
                "operation_address": f"{instruction.address:#x}",
                "match_call_address": f"{call.address:#x}",
                "broadcast_address": f"{broadcast.address:#x}",
                "zero_address": f"{instructions[zero_index].address:#x}",
            }
    return None


def _optimized_mask_operations(
    disassembly: Disassembly,
    functions: dict[str, object],
    source_name: str,
    platform: str,
    line_addresses: dict[int, list[Instruction]],
) -> dict[tuple[str, int], dict[str, object]]:
    report = functions.get("ct_mask")
    if not report or sorted(report.get("summary", {}).get("returned", [])) != ["bit"]:
        return {}
    expressions = {re.sub(r"\s+", "", item["expression"]) for item in report.get("return_expressions", [])}
    if expressions != {"0u-bit"} and expressions != {"0-bit"}:
        return {}
    result = {}
    for caller in ("native_select", "native_finish"):
        caller_report = functions.get(caller)
        if not caller_report:
            continue
        for call in caller_report["internal_calls"]:
            if call["callee"] != "ct_mask":
                continue
            line = call["line"]
            candidates = [
                (index, instruction)
                for index, instruction in enumerate(disassembly.instructions)
                if instruction.function == caller
            ]
            for index, instruction in candidates:
                proof = _mask_arithmetic_proof(
                    disassembly, instruction, index, caller, line, source_name, platform,
                )
                if proof:
                    proof.update({"caller": caller, "callee": "ct_mask", "line": line, "passed": True})
                    result[(caller, line)] = proof
                    line_addresses.setdefault(line, []).append(instruction)
                    break
    return result


def _loop_addresses(disassembly: Disassembly, loop: dict[str, object], source_name: str, outer_function: str) -> set[int]:
    addresses = set()
    for instruction in disassembly.instructions:
        if instruction.function != outer_function:
            continue
        for filename, line, _ in _instruction_locations(instruction):
            if (
                _same_source(filename, source_name) and line
                and (line == loop["condition_line"] or loop["body_start"] <= line <= loop["body_end"])
            ):
                addresses.add(instruction.address)
                break
    return addresses


def _aarch64_register_base(value: str) -> str | None:
    match = re.fullmatch(r"[wx]([12]?\d|30)", value.strip())
    return f"x{match.group(1)}" if match else None


def _branch_previous(nearby: list[Instruction], platform: str = "linux-x86_64") -> Instruction | None:
    mnemonics = {"cmp", "subs"} if platform == "linux-aarch64" else {"cmp", "test", "add", "sub", "inc", "dec", "and", "or", "xor", "neg"}
    return next(
        (item for item in reversed(nearby) if item.mnemonic in mnemonics),
        nearby[-1] if nearby else None,
    )


def _aarch64_flags_preserved(previous: Instruction, nearby: list[Instruction]) -> bool:
    found = False
    for candidate in nearby:
        if candidate is previous:
            if found:
                return False
            found = True
            continue
        if not found:
            continue
        if candidate.mnemonic in {
            "cmp", "cmn", "tst", "subs", "adds", "ands", "ccmp", "ccmn",
            "fcmp", "fcmpe", "fccmp", "fccmpe",
            "b", "bl", "br", "blr", "ret", "eret",
        } or _conditional(candidate, "linux-aarch64"):
            return False
    return found


def _counter_updated(previous: Instruction, nearby: list[Instruction], platform: str = "linux-x86_64") -> bool:
    if platform == "linux-aarch64":
        nearby = nearby[-64:]
        if not any(candidate is previous for candidate in nearby) or not _aarch64_flags_preserved(previous, nearby):
            return False
        if previous.mnemonic not in {"cmp", "subs"}:
            return False
        fields = [field.strip() for field in previous.operands.split(",")]
        counter_index = 0 if previous.mnemonic == "cmp" else 1
        if len(fields) <= counter_index:
            return False
        counter = _aarch64_register_base(fields[counter_index])
        if counter is None:
            return False
        for candidate in reversed(nearby):
            if candidate.mnemonic in {"cmp", "test"}:
                continue
            if candidate.mnemonic in {"b", "bl", "br", "blr", "ret", "eret"} or _conditional(candidate, platform):
                return False
            destinations = [field.strip() for field in candidate.operands.split(",")]
            if not destinations or _aarch64_register_base(destinations[0]) != counter:
                continue
            if candidate.mnemonic == "subs" and candidate is previous:
                return len(destinations) >= 3 and _aarch64_register_base(destinations[1]) == counter and bool(_att_immediates(candidate.operands))
            return (
                candidate.mnemonic in {"add", "sub", "adds", "subs"}
                and len(destinations) >= 3
                and _aarch64_register_base(destinations[1]) == counter
                and bool(_att_immediates(candidate.operands))
            )
        return False
    registers = {
        _register_base(text)
        for text in re.findall(r"%[A-Za-z][A-Za-z0-9]*", previous.operands)
    }
    registers.discard(None)
    return any(
        item.mnemonic in {"add", "sub", "inc", "dec"}
        and _register_base(_att_destination_register(item) or "") in registers
        for item in nearby
    )


def _linux_loop_backedge(
    instruction: Instruction,
    target_instruction: Instruction | None,
    previous: Instruction | None,
    nearby: list[Instruction],
    candidate_loops: list[dict[str, object]],
    disassembly: Disassembly,
    source_name: str,
    platform: str = "linux-x86_64",
) -> tuple[dict[str, object], str] | None:
    if (
        target_instruction is None
        or target_instruction.address >= instruction.address
        or previous is None
        or (platform == "linux-aarch64" and target_instruction.function != instruction.function)
    ):
        return None
    branch_lines = {line for _, line, _ in _instruction_locations(instruction)}
    target_lines = {line for _, line, _ in _instruction_locations(target_instruction)}
    comparisons = {"cmp", "subs"} if platform == "linux-aarch64" else {"cmp", "test"}
    for loop in candidate_loops:
        def associated(line: int | None) -> bool:
            return line is not None and (line == loop["condition_line"] or loop["body_start"] <= line <= loop["body_end"])

        target_mapped = any(associated(line) for line in target_lines)
        if platform == "linux-aarch64" and not target_mapped:
            continue
        branch_mapped = any(associated(line) for line in branch_lines)
        branch_near = any(line is not None and line <= loop["condition_line"] <= line + 6 for line in branch_lines)
        addresses = _loop_addresses(disassembly, loop, source_name, instruction.function)
        machine_bounded = bool(
            addresses and min(addresses) <= instruction.address
            and target_instruction.address <= max(addresses)
            and target_instruction.address >= min(addresses)
        )
        machine_prefix = bool(addresses and target_instruction.address <= min(addresses) and max(addresses) <= instruction.address)
        if not target_mapped and not (branch_mapped or branch_near) and not machine_bounded and not machine_prefix:
            continue
        if not branch_mapped and not branch_near and not machine_bounded:
            continue
        if previous.mnemonic in comparisons and _counter_updated(previous, nearby, platform):
            constants = _att_immediates(previous.operands)
            if platform == "linux-aarch64" and not constants:
                continue
            if constants & set(loop.get("public_constants", [])) and (target_mapped or machine_bounded or machine_prefix):
                return loop, "constant-public-backedge"
            if target_mapped:
                return loop, "source-mapped-public-backedge"
        if platform != "linux-aarch64" and previous.mnemonic in {"add", "sub", "inc", "dec"} and (target_mapped or machine_bounded or machine_prefix):
            return loop, "counter-public-backedge"
    return None


def _linux_branch_classification(
    instruction: Instruction,
    target_instruction: Instruction | None,
    previous: Instruction | None,
    nearby: list[Instruction],
    candidate_loops: list[dict[str, object]],
    disassembly: Disassembly,
    source_name: str,
    secret_line: bool,
    platform: str = "linux-x86_64",
) -> tuple[str, dict[str, object] | None]:
    backedge = _linux_loop_backedge(instruction, target_instruction, previous, nearby, candidate_loops, disassembly, source_name, platform)
    if backedge:
        return "fixed_public_loop_backedge", backedge[0]
    if secret_line:
        return "branch_on_secret_data_line", None
    address_mnemonics = {"adr", "adrp"} if platform == "linux-aarch64" else {"lea"}
    if previous and previous.mnemonic in {"cmp", "test"} and target_instruction:
        target_lines = {line for _, line, _ in _instruction_locations(target_instruction)}
        branch_lines = {line for _, line, _ in _instruction_locations(instruction)}
        for loop in candidate_loops:
            def associated(line: int | None) -> bool:
                return line is not None and (line == loop["condition_line"] or loop["body_start"] <= line <= loop["body_end"])
            if any(associated(line) for line in target_lines | branch_lines) or any(line is not None and line <= loop["condition_line"] <= line + 6 for line in branch_lines):
                if any(item.mnemonic in address_mnemonics for item in nearby):
                    return "fixed_public_loop_alias_guard", loop
                if any(associated(line) for line in target_lines):
                    return "fixed_public_loop_control_guard", loop
    return "unclassified_source_branch", None


def _stack_protector_branch(instruction: Instruction, target_instruction: Instruction | None, nearby: list[Instruction]) -> bool:
    if not target_instruction or not target_instruction.mnemonic.startswith("call") or "__stack_chk_fail" not in target_instruction.operands:
        return False
    if any(item.mnemonic == "sub" and "%fs:0x28" in item.operands for item in nearby[-2:]):
        return True
    return bool(
        nearby and nearby[-1].mnemonic == "cmp"
        and any(item.mnemonic == "mov" and "%fs:0x28" in item.operands for item in nearby[-3:])
    )


def _aarch64_stack_protector_branch(
    instruction: Instruction,
    target_instruction: Instruction | None,
    nearby: list[Instruction],
    disassembly: Disassembly,
) -> bool:
    if (
        instruction.mnemonic != "b.ne"
        or target_instruction is None
        or target_instruction.function != instruction.function
        or _branch_target(instruction) != target_instruction.address
        or not {"__stack_chk_guard", "__stack_chk_fail"}.issubset(disassembly.imports)
    ):
        return False
    try:
        target_index = next(
            index for index, candidate in enumerate(disassembly.instructions)
            if candidate.address == target_instruction.address
        )
    except StopIteration:
        return False
    for candidate in disassembly.instructions[target_index:target_index + 8]:
        if candidate.function != instruction.function:
            return False
        if candidate.mnemonic == "bl" and _call_target(candidate, disassembly)[1] == "__stack_chk_fail":
            break
        if candidate.mnemonic in {"b", "bl", "br", "blr", "ret", "eret"} or _conditional(candidate, "linux-aarch64"):
            return False
        if candidate.mnemonic not in {"ldr", "ldur", "ldp", "str", "stur", "stp", "add", "mov"}:
            return False
    else:
        return False

    def register(value: str) -> bool:
        return re.fullmatch(r"x(?:[12]?\d|30)", value) is not None

    def scalar_base(value: str) -> str | None:
        match = re.fullmatch(r"[wx]([12]?\d|30)", value.strip())
        return f"x{match.group(1)}" if match else None

    def load_parts(candidate: Instruction) -> tuple[str, str] | None:
        if candidate.mnemonic not in {"ldr", "ldur"}:
            return None
        fields = candidate.operands.split(",", 1)
        if len(fields) != 2:
            return None
        return fields[0].strip(), fields[1].replace(" ", "")

    def last_load(register_name: str, end: int) -> tuple[int, str] | None:
        for index in range(end - 1, -1, -1):
            candidate = nearby[index]
            parts = load_parts(candidate)
            if parts and parts[0] == register_name:
                return index, parts[1]
            if candidate.mnemonic in {"bl", "blr"}:
                return None
            destination = candidate.operands.split(",", 1)[0]
            if candidate.mnemonic not in {"cmp", "str", "strb", "stur", "sturb", "stp"} and scalar_base(destination) == register_name:
                return None
        return None

    compare_index = next((
        index for index in range(len(nearby) - 1, -1, -1)
        if nearby[index].mnemonic in {"cmp", "subs"}
    ), None)
    if compare_index is None or not _aarch64_flags_preserved(nearby[compare_index], nearby):
        return False
    comparison = nearby[compare_index]
    fields = [field.strip() for field in comparison.operands.split(",")]
    if comparison.mnemonic == "cmp" and len(fields) == 2:
        pairs = (fields, list(reversed(fields)))
    elif comparison.mnemonic == "subs" and len(fields) == 3 and fields[0] == fields[1]:
        pairs = ([fields[1], fields[2]],)
    elif comparison.mnemonic == "subs" and len(fields) == 3 and fields[0] == fields[2]:
        pairs = ([fields[2], fields[1]],)
    else:
        return False

    def verified_pair(saved: str, expected: str) -> bool:
        if saved == expected or not register(saved) or not register(expected):
            return False
        expected_load = last_load(expected, compare_index)
        if expected_load is None:
            return False
        expected_index, expected_memory = expected_load
        pointer_match = re.fullmatch(r"\[(x\d+)\]", expected_memory)
        if pointer_match is None or not register(pointer_match.group(1)):
            return False
        pointer = pointer_match.group(1)
        pointer_load = last_load(pointer, expected_index)
        if pointer_load is None:
            return False
        pointer_index, pointer_memory = pointer_load
        pointer_address = re.fullmatch(r"\[(x\d+),#([0-9]+)\]", pointer_memory)
        if pointer_address is None or pointer_address.group(1) != pointer:
            return False
        page_index = next((
            index for index in range(pointer_index - 1, -1, -1)
            if nearby[index].mnemonic == "adrp"
            and scalar_base(nearby[index].operands.split(",", 1)[0]) == pointer
        ), None)
        if page_index is None:
            return False
        for candidate in nearby[page_index + 1:pointer_index]:
            if candidate.mnemonic in {"b", "bl", "br", "blr", "ret", "eret"} or _conditional(candidate, "linux-aarch64"):
                return False
            destination = candidate.operands.split(",", 1)[0]
            if candidate.mnemonic not in {"cmp", "str", "strb", "stur", "sturb", "stp"} and scalar_base(destination) == pointer:
                return False
        for candidate in nearby[pointer_index + 1:expected_index]:
            if candidate.mnemonic in {"bl", "blr"}:
                return False
            destinations = [field.strip() for field in candidate.operands.split(",")]
            if candidate.mnemonic not in {"cmp", "str", "strb", "stur", "sturb", "stp"} and pointer in {scalar_base(value) for value in destinations[:2]}:
                return False
        saved_load = last_load(saved, compare_index)
        if saved_load is None:
            return False
        _, saved_memory = saved_load
        return re.fullmatch(r"\[(?:sp|x29)(?:,#-?(?:0[xX][0-9A-Fa-f]+|\d+))?\]", saved_memory) is not None

    return any(verified_pair(saved, expected) for saved, expected in pairs)


def _stack_probe_branch(
    instruction: Instruction,
    target_instruction: Instruction | None,
    previous: Instruction | None,
    report: dict[str, object] | None,
    disassembly: Disassembly,
) -> bool:
    if (
        not report or not target_instruction or not previous
        or not (report["line"] <= instruction.line <= report["end_line"])
        or target_instruction.address >= instruction.address
        or target_instruction.mnemonic != "sub" or previous.mnemonic != "cmp"
        or 0x1000 not in _att_immediates(target_instruction.operands)
        or "%rsp" not in target_instruction.operands or "%rsp" not in previous.operands
        or target_instruction not in _function_instructions(disassembly, instruction.function)[:16]
    ):
        return False
    addresses = [item.address for item in disassembly.instructions]
    try:
        target_index = addresses.index(target_instruction.address)
        instruction_index = addresses.index(instruction.address)
    except ValueError:
        return False
    return any(
        item.mnemonic.startswith("or") and 0 in _att_immediates(item.operands) and "%rsp" in item.operands
        for item in disassembly.instructions[target_index + 1:instruction_index]
    )


def _public_cpython_assert(
    instruction: Instruction,
    target_instruction: Instruction | None,
    disassembly: Disassembly | None = None,
) -> bool:
    header = Path(instruction.file).name.lower() if instruction.file else ""
    if not ((header == "object.h" and instruction.line in {284, 285}) or (header == "bytesobject.h" and instruction.line == 25)):
        return False
    if target_instruction is None or disassembly is None or target_instruction.function != instruction.function:
        return False

    def assertion_call(candidate: Instruction) -> bool:
        return (
            candidate.mnemonic == "bl" or candidate.mnemonic.startswith("call")
        ) and _call_target(candidate, disassembly)[1] == "__assert_fail"

    addresses = [item.address for item in disassembly.instructions]
    try:
        start = addresses.index(target_instruction.address)
    except ValueError:
        return False
    if disassembly.instructions[start] is not target_instruction or _branch_target(instruction) != target_instruction.address:
        return False
    if assertion_call(target_instruction):
        return True
    for candidate in disassembly.instructions[start:start + 8]:
        if candidate.function != instruction.function:
            return False
        if assertion_call(candidate):
            return True
        if (
            candidate.mnemonic.startswith(("call", "j", "ret"))
            or candidate.mnemonic in {"b", "bl", "br", "blr", "eret"}
            or _conditional(candidate, "linux-aarch64")
        ):
            return False
    return False


def _bounded_cpython_call(
    instructions: list[Instruction], start: int, symbol: str
) -> Instruction | None:
    for candidate in instructions[start:start + 8]:
        if candidate.mnemonic.startswith("call"):
            return candidate if symbol in candidate.operands else None
        if candidate.mnemonic.startswith(("j", "ret")):
            return None
    return None


def _public_cpython_refcount(
    instruction: Instruction,
    disassembly: Disassembly,
    function_report: dict[str, object] | None,
    free_threaded: bool,
) -> bool:
    if not free_threaded or not function_report or not function_report.get("public_machine_lines"):
        return False
    instructions = disassembly.instructions

    def is_refcount_header(candidate: Instruction) -> bool:
        return bool(candidate.file) and Path(candidate.file).name.lower() == "refcount.h"

    expected_mnemonics = {366: "je", 371: "jne", 374: "jne"}
    if (
        not is_refcount_header(instruction)
        or instruction.mnemonic != expected_mnemonics.get(instruction.line)
    ):
        return False
    try:
        index = next(index for index, candidate in enumerate(instructions) if candidate is instruction)
    except StopIteration:
        return False
    if instruction.line == 366:
        start = index
    else:
        start = next((
            candidate_index
            for candidate_index in range(index - 1, max(-1, index - 13), -1)
            if instructions[candidate_index].line == 366
            and is_refcount_header(instructions[candidate_index])
        ), None)
    if start is None or start < 1:
        return False
    previous = instructions[start - 1]
    if previous.mnemonic != "cmp" or "0xffffffff" not in previous.operands:
        return False
    block = instructions[start:start + 14]
    sequence = (
        (366, "je"),
        (None, "mov"),
        (None, "cmp"),
        (371, "jne"),
        (None, "dec"),
        (None, "mov"),
        (374, "jne"),
    )
    if len(block) < len(sequence):
        return False
    for candidate, (line, mnemonic) in zip(block, sequence):
        if (
            candidate.function != instruction.function
            or candidate.mnemonic != mnemonic
            or (line is not None and (candidate.line != line or not is_refcount_header(candidate)))
        ):
            return False
    if "%fs:" not in block[1].operands:
        return False
    if _bounded_cpython_call(instructions, start + len(sequence), "_Py_MergeZeroLocalRefcount") is None:
        return False
    owned_target = _branch_target(block[3])
    try:
        shared_start = next(
            index for index, candidate in enumerate(instructions) if candidate.address == owned_target
        )
    except StopIteration:
        return False
    shared = _bounded_cpython_call(instructions, shared_start, "_Py_DecRefShared")
    if shared is None:
        return False
    immortal_target = _branch_target(block[0])
    return (
        immortal_target is not None
        and immortal_target == _branch_target(block[6])
        and immortal_target > shared.address
    )


def _load_dwarf():
    if str(ROOT) not in sys.path:
        sys.path.insert(0, str(ROOT))
    sys.modules.setdefault("analysis.native_audit", sys.modules[__name__])
    from analysis import native_dwarf
    return native_dwarf


def _source_cleanup_complete(call: dict[str, object]) -> bool:
    evidence = call.get("length_evidence")
    return (
        call.get("complete") is True
        and isinstance(evidence, dict)
        and evidence.get("passed") is True
    )


def _secure_zero_body_proof(
    disassembly: Disassembly,
    platform: str,
    source_name: str,
    report: dict[str, object],
) -> dict[str, object]:
    body = sorted(_function_instructions(disassembly, "secure_zero"), key=lambda item: item.address)
    positions = {item.address: index for index, item in enumerate(body)}
    zero_stores = {
        item.address for item in body
        if _context_zero_store(disassembly, item, platform)[0]
    }
    source_lines = sorted({
        line for item in body for filename, line, _ in _instruction_locations(item)
        if _same_source(filename, source_name) and line
        and report.get("line", 0) <= line <= report.get("end_line", -1)
    })
    result: dict[str, object] = {
        "passed": False,
        "instruction_count": len(body),
        "source_lines": source_lines,
        "zero_store_addresses": [f"{address:#x}" for address in sorted(zero_stores)],
        "normal_return_addresses": [],
        "all_normal_returns_covered": False,
        "errors": [],
    }
    if not body or len(positions) != len(body) or not zero_stores or not source_lines:
        result["errors"].append("empty body, duplicate addresses, missing zero stores, or missing source coverage")
        return result

    def successors(item: Instruction) -> list[int] | None:
        index = positions[item.address]
        following = body[index + 1].address if index + 1 < len(body) else None
        mnemonic = item.mnemonic.lower()
        if mnemonic.startswith("ret"):
            return []
        if item.mnemonic in {"br", "blr", "eret"}:
            return None
        if _conditional(item, platform):
            target = _branch_target(item)
            if target not in positions or following is None:
                return None
            return [target, following]
        if mnemonic in {"b", "jmp", "jmpq"}:
            target = _branch_target(item)
            return [target] if target in positions else None
        if mnemonic.startswith("j"):
            return None
        if (mnemonic.startswith("call") or mnemonic == "bl") and _call_target(item, disassembly)[1] in {"__stack_chk_fail", "__assert_fail"}:
            return []
        return [following] if following is not None else None

    reachable: set[int] = set()
    pending = [body[0].address]
    valid = True
    while pending:
        address = pending.pop()
        if address in reachable:
            continue
        reachable.add(address)
        next_addresses = successors(body[positions[address]])
        if next_addresses is None:
            valid = False
            continue
        pending.extend(next_addresses)
    returns = sorted(item.address for item in body if item.mnemonic.lower().startswith("ret") and item.address in reachable)
    result["normal_return_addresses"] = [f"{address:#x}" for address in returns]
    if not valid or not returns or not zero_stores & reachable:
        result["errors"].append("unresolved control flow, no reachable normal return, or no reachable zero store")
        return result

    def reaches_without_zero(goal: int, excluded_edge: tuple[int, int] | None = None) -> bool:
        seen: set[int] = set()
        todo = [body[0].address]
        while todo:
            address = todo.pop()
            if address in zero_stores or address in seen:
                continue
            if address == goal:
                return True
            seen.add(address)
            next_addresses = successors(body[positions[address]])
            if next_addresses is not None:
                todo.extend(next_address for next_address in next_addresses if (address, next_address) != excluded_edge)
        return False

    uncovered = [address for address in returns if reaches_without_zero(address)]
    result["zero_store_uncovered_return_addresses"] = [f"{address:#x}" for address in uncovered]
    zero_length_edge = None
    if len(uncovered) == 1:
        length_register = "x1" if platform.startswith("win-arm") or platform.endswith("aarch64") else "rdx" if platform.startswith("win") else "rsi"
        branch_index = 1 if len(body) > 1 else 0
        test = body[0] if body else None
        branch = body[branch_index] if len(body) > branch_index else None
        if branch and _conditional(branch, platform) and _branch_target(branch) == uncovered[0]:
            target = body[positions[uncovered[0]]]
            fields = _machine_fields(test.operands) if test else []
            register = _argument_register(fields[0], platform) if fields else None
            test_is_zero = bool(
                test and test.mnemonic == "test" and len(fields) == 2
                and register == length_register
                and _argument_register(fields[1], platform) == length_register
                and branch.mnemonic in {"je", "jz", "b.eq"}
            )
            if test_is_zero and target.mnemonic.startswith("ret"):
                zero_length_edge = (branch.address, target.address)
                result["zero_length_exit"] = {
                    "test_address": f"{test.address:#x}",
                    "branch_address": f"{branch.address:#x}",
                    "return_address": f"{target.address:#x}",
                    "length_register": length_register,
                    "condition": "entry length == 0",
                    "coverage": "no byte store is required for a zero-length object",
                }
    final_uncovered = [address for address in returns if reaches_without_zero(address, zero_length_edge)]
    result["uncovered_return_addresses"] = [f"{address:#x}" for address in final_uncovered]
    result["all_normal_returns_covered"] = not final_uncovered
    result["passed"] = not final_uncovered
    if final_uncovered:
        result["errors"].append("a normal return is reachable without a verified zero store or exact entry-zero-length exit")
    return result


def _machine_fields(operands: str) -> list[str]:
    operands = operands.split("//", 1)[0]
    fields = []
    start = 0
    depth = 0
    for index, char in enumerate(operands):
        if char in "([":
            depth += 1
        elif char in ")]":
            depth -= 1
        elif char == "," and depth == 0:
            fields.append(operands[start:index].strip())
            start = index + 1
    fields.append(operands[start:].strip())
    return fields


def _machine_immediate(value: str) -> int | None:
    text = value.strip()
    if text.startswith(("#", "$")):
        text = text[1:]
    sign = -1 if text.startswith("-") else 1
    unsigned = text[1:] if text[:1] in {"+", "-"} else text
    if re.fullmatch(r"[0-9A-Fa-f]+[hH]", unsigned):
        return sign * int(unsigned[:-1], 16)
    if not re.fullmatch(r"(?:0[xX][0-9A-Fa-f]+|[0-9]+)", unsigned):
        return None
    return sign * int(unsigned, 0)


def _argument_register(value: str, platform: str) -> str | None:
    if platform.startswith("win-arm") or platform.endswith("aarch64"):
        return _aarch64_register_base(value)
    return _register_base(value)


def _trace_machine_argument(
    disassembly: Disassembly,
    call: Instruction,
    register: str,
    expected_bytes: int | None,
    platform: str,
) -> dict[str, object]:
    pointer = expected_bytes is None
    body = [item for item in disassembly.instructions if item.function == call.function and item.address < call.address]
    current = register
    windows = platform.startswith("win")
    aarch64 = platform.startswith("win-arm") or platform.endswith("aarch64")
    for candidate in reversed(body[-32:]):
        if _machine_control_flow(candidate, platform):
            return {"passed": False, "detail": f"argument trace crosses control flow at {candidate.address:#x}"}
        fields = _machine_fields(candidate.operands)
        if not fields:
            continue
        destination = fields[0] if windows or aarch64 else fields[-1]
        destination_register = _argument_register(destination, platform)
        mnemonic = candidate.mnemonic.lower()
        if pointer and mnemonic == "lea" and len(fields) == 2 and destination_register == current:
            address = (fields[1] if windows else fields[0]).strip()
            if windows:
                stack_address = re.fullmatch(
                    r"\[(?:[er]?sp|[er]?bp)(?:\s*[+-]\s*(?:0[xX][0-9A-Fa-f]+|\d+|[0-9A-Fa-f]+h))?\]",
                    address, re.IGNORECASE,
                )
            else:
                stack_address = re.fullmatch(
                    r"(?:-?(?:0[xX][0-9A-Fa-f]+|\d+|[0-9A-Fa-f]+h))?\(%(?:[er]?sp|[er]?bp)\)",
                    address, re.IGNORECASE,
                )
            if stack_address:
                return {
                    "passed": True, "kind": "stack-lea", "register": register,
                    "origin_address": f"{candidate.address:#x}", "origin": candidate.raw,
                }
            return {"passed": False, "detail": "pointer argument is not a stack-address calculation"}
        if pointer and aarch64 and mnemonic in {"add", "sub"} and len(fields) == 3 and destination_register == current:
            if fields[1] in {"sp", "x29"} and _machine_immediate(fields[2]) is not None:
                return {
                    "passed": True, "kind": "stack-add", "register": register,
                    "origin_address": f"{candidate.address:#x}", "origin": candidate.raw,
                }
            return {"passed": False, "detail": "pointer argument is not a frame-relative add/sub"}
        if mnemonic.startswith("mov") and len(fields) == 2 and destination_register == current:
            source = fields[1] if windows or aarch64 else fields[0]
            if not pointer:
                immediate = _machine_immediate(source)
                if immediate is not None:
                    if immediate == expected_bytes:
                        return {
                            "passed": True, "kind": "constant-length", "register": register,
                            "expected_bytes": expected_bytes, "actual_bytes": immediate,
                            "origin_address": f"{candidate.address:#x}", "origin": candidate.raw,
                        }
                    return {"passed": False, "detail": f"length argument is {immediate}, expected {expected_bytes}"}
            source_register = _argument_register(source, platform)
            if source_register is not None:
                current = source_register
                continue
            return {"passed": False, "detail": "argument register has an unsupported value origin"}
        if mnemonic not in {"cmp", "cmn", "test", "tst", "str", "stur", "strb", "sturb", "strh", "sturh", "stp"} and destination_register == current:
            return {"passed": False, "detail": f"argument register is overwritten by {mnemonic} at {candidate.address:#x}"}
    return {"passed": False, "detail": f"no verified origin for argument register {current}"}


def _direct_call_arguments(
    disassembly: Disassembly,
    call: Instruction,
    platform: str,
    expected_bytes: int | None,
) -> dict[str, object]:
    if not isinstance(expected_bytes, int) or expected_bytes <= 0:
        return {"passed": False, "detail": "source cleanup has no positive numeric byte count"}
    if platform == "win32":
        body = [item for item in disassembly.instructions if item.function == call.function and item.address < call.address]
        pushes = []
        for candidate in reversed(body[-32:]):
            if _machine_control_flow(candidate, platform):
                break
            if candidate.mnemonic == "push":
                pushes.append(candidate)
                if len(pushes) == 2:
                    break
        if len(pushes) != 2:
            return {"passed": False, "detail": "win32 call does not have two adjacent traceable stack arguments"}
        pointer_push, length_push = pushes
        if not body or body[-1] is not pointer_push:
            return {"passed": False, "detail": "win32 pointer push is not adjacent to the call"}
        actual = _machine_immediate(length_push.operands)
        pointer_fields = _machine_fields(pointer_push.operands)
        pointer = {"passed": False, "detail": "win32 pointer is not pushed from a register"}
        if len(pointer_fields) == 1:
            register = _argument_register(pointer_fields[0], platform)
            if register:
                pointer = _trace_machine_argument(disassembly, pointer_push, register, None, platform)
        length = {
            "passed": actual == expected_bytes, "kind": "stack-constant-length",
            "expected_bytes": expected_bytes, "actual_bytes": actual,
            "origin_address": f"{length_push.address:#x}",
        }
        return {
            "passed": pointer["passed"] is True and length["passed"] is True,
            "convention": "win32-cdecl", "pointer": pointer, "length": length,
        }
    if platform.startswith("win-arm") or platform.endswith("aarch64"):
        pointer_register, length_register = "x0", "x1"
        convention = "aarch64"
    elif platform.startswith("win"):
        pointer_register, length_register = "rcx", "rdx"
        convention = "win64"
    else:
        pointer_register, length_register = "rdi", "rsi"
        convention = "sysv-amd64"
    pointer = _trace_machine_argument(disassembly, call, pointer_register, None, platform)
    length = _trace_machine_argument(disassembly, call, length_register, expected_bytes, platform)
    return {
        "passed": pointer["passed"] is True and length["passed"] is True,
        "convention": convention, "pointer": pointer, "length": length,
    }


def _msvc_lea_parts(instruction: Instruction) -> tuple[str, str, int] | None:
    if instruction.mnemonic != "lea":
        return None
    fields = _machine_fields(instruction.operands)
    if len(fields) != 2:
        return None
    destination = _register_base(fields[0])
    match = re.fullmatch(
        r"\[([A-Za-z][A-Za-z0-9]*)(?:\s*([+-])\s*(0[xX][0-9A-Fa-f]+|\d+|[0-9A-Fa-f]+h))?\]",
        fields[1], re.IGNORECASE,
    )
    if destination is None or not match:
        return None
    base = _register_base(match.group(1))
    if base is None:
        return None
    offset = _machine_immediate(match.group(3) or "0")
    if offset is None:
        return None
    return destination, base, -offset if match.group(2) == "-" else offset


def _msvc_register_dataflow(
    disassembly: Disassembly,
    function: str,
) -> tuple[dict[int, dict[str, tuple | None]], dict[int, set[int]], bool]:
    body = sorted(_function_instructions(disassembly, function), key=lambda item: item.address)
    positions = {item.address: index for index, item in enumerate(body)}
    predecessors = {item.address: set() for item in body}

    def successors(item: Instruction) -> list[int] | None:
        index = positions[item.address]
        following = body[index + 1].address if index + 1 < len(body) else None
        mnemonic = item.mnemonic.lower()
        if mnemonic.startswith("ret"):
            return []
        if _conditional(item, "win-amd64"):
            target = _branch_target(item)
            if target not in positions or following is None:
                return None
            return [target, following]
        if mnemonic in {"jmp", "jmpq"}:
            target = _branch_target(item)
            if target in positions:
                return [target]
            return None if "ptr" in item.operands else []
        return [following] if following is not None else []

    for item in body:
        next_addresses = successors(item)
        if next_addresses:
            for address in next_addresses:
                predecessors[address].add(item.address)
    registers = {"rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "rsp", *(f"r{index}" for index in range(8, 16))}
    before: dict[int, dict[str, tuple | None] | None] = {item.address: None for item in body}
    after: dict[int, dict[str, tuple | None]] = {}
    valid = True

    def join(left: dict[str, tuple | None], right: dict[str, tuple | None]) -> dict[str, tuple | None]:
        return {
            register: left.get(register) if left.get(register) == right.get(register) else None
            for register in registers
        }

    def transfer(item: Instruction, state: dict[str, tuple | None]) -> dict[str, tuple | None]:
        result = dict(state)
        mnemonic = item.mnemonic.lower()
        if mnemonic.startswith("call"):
            for register in {"rax", "rcx", "rdx", "r8", "r9", "r10", "r11"}:
                result[register] = None
            return result
        if mnemonic.startswith(("rep", "movs", "stos", "lods", "scas")):
            return {register: None for register in registers}
        fields = _machine_fields(item.operands)
        destination = _register_base(fields[0]) if fields else None
        if mnemonic in {"mul", "div", "idiv"}:
            result["rax"] = None
            result["rdx"] = None
            return result
        if mnemonic == "xchg" and len(fields) == 2:
            if destination:
                result[destination] = None
            other = _register_base(fields[1])
            if other:
                result[other] = None
            return result
        if destination is None or mnemonic in {"cmp", "test", "nop", "push"}:
            return result
        if mnemonic.startswith("mov"):
            source = fields[1] if len(fields) == 2 else ""
            immediate = _machine_immediate(source)
            source_register = _register_base(source)
            if immediate is not None:
                result[destination] = ("const", immediate)
            elif source_register is not None:
                result[destination] = result.get(source_register)
            else:
                result[destination] = None
            return result
        if mnemonic == "xor" and len(fields) == 2:
            source = _register_base(fields[1])
            result[destination] = ("const", 0) if source == destination else None
            return result
        if mnemonic == "lea":
            parts = _msvc_lea_parts(item)
            if parts is None:
                result[destination] = None
                return result
            _, base, offset = parts
            if base in {"rsp", "rbp", "esp", "ebp"}:
                result[destination] = ("stack", base, offset)
            else:
                value = result.get(base)
                if value and value[0] in {"const", "stack"}:
                    result[destination] = (*value[:2], value[2] + offset) if value[0] == "stack" else ("const", value[1] + offset)
                else:
                    result[destination] = None
            return result
        if mnemonic in {"add", "sub", "inc", "dec"}:
            amount = 1 if mnemonic in {"inc", "dec"} else _machine_immediate(fields[1] if len(fields) > 1 else "")
            if amount is None:
                result[destination] = None
                return result
            if mnemonic in {"sub", "dec"}:
                amount = -amount
            value = result.get(destination)
            if value and value[0] == "const":
                result[destination] = ("const", value[1] + amount)
            elif value and value[0] == "stack":
                result[destination] = ("stack", value[1], value[2] + amount)
            else:
                result[destination] = None
            return result
        result[destination] = None
        return result

    if body:
        before[body[0].address] = {register: None for register in registers}
    pending = [body[0].address] if body else []
    while pending:
        address = pending.pop()
        item = body[positions[address]]
        state = before[address]
        if state is None:
            continue
        computed = transfer(item, state)
        after[address] = computed
        next_addresses = successors(item)
        if next_addresses is None:
            valid = False
            continue
        for next_address in next_addresses:
            previous = before[next_address]
            joined = computed if previous is None else join(previous, computed)
            if previous != joined:
                before[next_address] = joined
                pending.append(next_address)
    return after, predecessors, valid


def _msvc_inline_zero_loop(
    disassembly: Disassembly,
    store: Instruction,
    caller: str,
    call: dict[str, object],
    source_name: str,
) -> dict[str, object] | None:
    if store.mnemonic != "mov":
        return None
    fields = _machine_fields(store.operands)
    if len(fields) != 2:
        return None
    address = re.fullmatch(r"byte ptr \[([A-Za-z][A-Za-z0-9]*)\]", fields[0], re.IGNORECASE)
    pointer = _register_base(address.group(1)) if address else None
    zero_source = _register_base(fields[1])
    if pointer is None or zero_source is None:
        return None
    expected = call.get("length_evidence", {}).get("expected_bytes")
    result: dict[str, object] = {
        "passed": False,
        "kind": "msvc-fixed-count-zero-loop",
        "caller": caller,
        "line": call["line"],
        "target": call["target"],
        "expected_bytes": expected,
        "errors": [],
    }
    if not isinstance(expected, int) or expected <= 0:
        result["errors"].append("source cleanup has no positive numeric byte count")
        return result
    body = sorted(_function_instructions(disassembly, caller), key=lambda item: item.address)
    positions = {item.address: index for index, item in enumerate(body)}
    if store.address not in positions:
        return None
    index = positions[store.address]
    if index < 1 or index + 3 >= len(body):
        return None
    setup_index = index - 1
    if body[setup_index].mnemonic.startswith("nop"):
        setup_index -= 1
    if setup_index < 0:
        return None
    setup = body[setup_index]
    update, decrement, branch = body[index + 1:index + 4]
    setup_parts = _msvc_lea_parts(setup)
    update_parts = _msvc_lea_parts(update)
    decrement_fields = _machine_fields(decrement.operands)
    counter = _register_base(decrement_fields[0]) if decrement_fields else None
    if (
        setup_parts is None or setup_parts[0] != pointer or setup_parts[1] not in {"rsp", "rbp", "esp", "ebp"}
        or update_parts != (pointer, pointer, 1)
        or decrement.mnemonic != "sub" or counter is None
        or len(decrement_fields) != 2 or _machine_immediate(decrement_fields[1]) != 1
        or branch.mnemonic != "jne" or _branch_target(branch) != store.address
    ):
        if any(_conditional(item, "win-amd64") and _branch_target(item) == store.address for item in body[index + 1:index + 4]):
            result["errors"].append("zero-store backedge does not match the exact one-byte fixed-count loop")
            return result
        return None
    proof_instructions = body[setup_index:index + 4]
    if any(
        not any(_same_source(filename, source_name) and line == call["line"] for filename, line, _ in _instruction_locations(item))
        for item in proof_instructions
    ):
        result["errors"].append("loop instructions do not all map to the required cleanup call line")
        return result
    states, predecessors, valid = _msvc_register_dataflow(disassembly, caller)
    previous = body[index - 1]
    expected_predecessors = {
        store.address: {previous.address, branch.address},
        update.address: {store.address},
        decrement.address: {update.address},
        branch.address: {decrement.address},
    }
    if not valid or any(predecessors.get(address) != expected for address, expected in expected_predecessors.items()):
        result["errors"].append("loop CFG is unresolved or has an additional external entry")
        return result
    state = states.get(setup.address)
    if state is None:
        result["errors"].append("no must-dataflow state reaches the loop setup")
        return result
    pointer_value = state.get(pointer)
    counter_value = state.get(counter)
    zero_value = state.get(zero_source)
    result.update({
        "setup_address": f"{setup.address:#x}",
        "store_address": f"{store.address:#x}",
        "backedge_address": f"{branch.address:#x}",
        "pointer": {"register": pointer, "value": pointer_value},
        "counter": {"register": counter, "value": counter_value},
        "zero_source": {"register": zero_source, "value": zero_value},
        "exact_loop_predecessors": True,
        "width": 1,
        "iterations": expected,
    })
    if pointer_value is None or pointer_value[0] != "stack":
        result["errors"].append("loop pointer is not a proven stack address")
    if counter_value != ("const", expected):
        result["errors"].append("loop counter does not equal the source cleanup byte count on every entry path")
    if zero_value != ("const", 0):
        result["errors"].append("loop store source is not proven zero on every entry path")
    result["passed"] = not result["errors"]
    return result


def _audit_machine(module: str, metadata: dict[str, object], source: dict[str, object], archive: Path, directory: Path) -> dict[str, object]:
    binary = Path(metadata["loaded_binary"]["path"]).resolve()
    expected_hash = metadata["binary"]["sha256"]
    if metadata["loaded_binary"].get("source") != "verified-per-user-copy":
        raise RuntimeError("machine audit requires the verified per-user loaded copy")
    if binary.name != metadata["binary"].get("filename"):
        raise RuntimeError("machine audit loaded path differs from the manifest binary filename")
    actual_hash = sha256(binary.read_bytes())
    if actual_hash != expected_hash or actual_hash != metadata["loaded_binary"]["sha256"]:
        raise RuntimeError("loaded binary hash changed before disassembly")
    header = _binary_header(binary, metadata["target"])
    for key, value in header.items():
        if metadata["binary"].get(key) != value:
            raise RuntimeError(f"manifest binary {key} mismatch: {metadata['binary'].get(key)} != {value}")
    family = metadata["compiler"].get("family")
    argv = metadata["compiler"].get("argv")
    if not isinstance(argv, list) or not argv or not all(isinstance(item, str) for item in argv):
        raise RuntimeError("manifest does not contain the complete compiler argv")
    if not any(Path(item).name == f"{module}.c" for item in argv):
        raise RuntimeError("compiler argv does not name the audited C source")
    if metadata["compiler"].get("returncode") != 0 or not isinstance(metadata["compiler"].get("version"), dict):
        raise RuntimeError("manifest lacks a successful compiler identity invocation")
    records: list[dict[str, object]] = []
    directory.mkdir(parents=True, exist_ok=True)
    addr2line_evidence = None
    if family == "msvc":
        if os.name != "nt":
            raise RuntimeError("MSVC artifact audit requires a Windows host")
        tool_path, environment = _msvc_tool(metadata, archive)
        version = _run_command([str(tool_path), "/?"], environment, binary.parent)
        command = [
            str(tool_path), "/nologo", "/DISASM:NOBYTES", "/LINENUMBERS", "/SYMBOLS",
            "/IMPORTS", "/HEADERS", str(binary),
        ]
        main = _run_command(command, environment, binary.parent)
        records.extend([version, main])
        diagnostic = _save_tool_output(directory / f"{module}.dumpbin.txt", records)
        if version["returncode"] not in {0, 1100} or "COFF/PE Dumper Version" not in _decode_record(version):
            raise RuntimeError(f"dumpbin version query failed; see {diagnostic['path']}")
        if main["returncode"]:
            raise RuntimeError(f"dumpbin failed with {main['returncode']}; see {diagnostic['path']}")
        disassembly = _parse_dumpbin(_decode_record(main))
        pdb = _validate_pdb(metadata, archive.parent)
        mapper = DbgHelpMapper(binary, pdb)
        symbol_evidence: dict[str, object] = {"kind": "DbgHelp/PDB", "path": str(pdb), "sha256": sha256(pdb.read_bytes())}
        commands = [main]
        expected_architecture = f"{header['machine']:04x}"
    elif family in {"gcc", "clang"}:
        if os.name == "nt":
            raise RuntimeError("GCC/Clang ELF artifact audit requires a non-Windows host")
        tool_path, environment = _objdump_tool(metadata)
        version = _run_command([str(tool_path), "--version"], environment, binary.parent)
        command = [
            str(tool_path), "--file-headers", "--disassemble", "--line-numbers",
            "--no-show-raw-insn", "--wide", str(binary),
        ]
        symbols_command = [str(tool_path), "--dynamic-syms", "--wide", str(binary)]
        main = _run_command(command, environment, binary.parent)
        symbols = _run_command(symbols_command, environment, binary.parent)
        records.extend([version, main, symbols])
        diagnostic = _save_tool_output(directory / f"{module}.objdump.txt", records)
        if version["returncode"] or not (version["stdout"] or version["stderr"]):
            raise RuntimeError(f"objdump version query failed; see {diagnostic['path']}")
        if main["returncode"] or symbols["returncode"]:
            raise RuntimeError(f"objdump failed; see {diagnostic['path']}")
        disassembly = _parse_objdump(_decode_record(main), _decode_record(symbols))
        addr2line_path = _addr2line_tool(metadata, tool_path, environment)
        addr2line_version = _run_command([str(addr2line_path), "--version"], environment, binary.parent)
        addr2line_diagnostic_path = directory / f"{module}.addr2line.txt"
        if addr2line_version["returncode"] or "addr2line" not in _decode_record(addr2line_version).lower():
            _save_tool_output(addr2line_diagnostic_path, [addr2line_version])
            raise RuntimeError(f"addr2line version query failed; see {addr2line_diagnostic_path}")
        addr2line_records, addr2line_diagnostic, addr2line_stats = _apply_addr2line(
            disassembly, addr2line_path, environment, binary,
            addr2line_diagnostic_path, [addr2line_version],
        )
        addr2line_evidence = {
            "path": str(addr2line_path),
            "version": _json_command(addr2line_version),
            "commands": [_brief_command(record) for record in addr2line_records[1:]],
            "diagnostic": addr2line_diagnostic,
            "stats": addr2line_stats,
        }
        mapper = None
        symbol_evidence = {"kind": "DWARF via objdump -l plus addr2line -f -i inline frames", "path": str(binary), "sha256": actual_hash}
        commands = [main, symbols]
        expected_architecture = "i386:x86-64" if metadata["target"]["platform"] == "linux-x86_64" else "aarch64"
    else:
        raise RuntimeError(f"unsupported compiler family for disassembly: {family}")
    try:
        if mapper is not None:
            for instruction in disassembly.instructions:
                outer = mapper.line(instruction.address)
                inner = mapper.inline_line(instruction.address) or outer
                if outer:
                    instruction.call_file, instruction.call_line = outer
                if inner:
                    instruction.file, instruction.line = inner
        for instruction in disassembly.instructions:
            if instruction.call_line is None:
                instruction.call_file, instruction.call_line = instruction.file, instruction.line
    finally:
        if mapper is not None:
            mapper.close()
    violations: list[dict[str, object]] = []
    architecture_matches = bool(disassembly.architecture and expected_architecture.lower() in disassembly.architecture.lower())
    if not architecture_matches:
        violations.append(_machine_violation("disassembly_architecture_mismatch", f"expected {expected_architecture}, parsed {disassembly.architecture}"))
    if "PyObject_IsTrue" in disassembly.imports:
        violations.append(_machine_violation("forbidden_import", "PyObject_IsTrue is present in actual imports/references"))
    source_name = metadata["source"]["name"].lower()
    functions = source["functions"]
    if family == "msvc":
        _bind_windows_function_ranges(disassembly, functions, source_name)
    line_addresses: dict[int, list[Instruction]] = {}
    for instruction in disassembly.instructions:
        seen_lines = set()
        for filename, line, _ in _instruction_locations(instruction):
            if _same_source(filename, source_name) and line and line not in seen_lines:
                line_addresses.setdefault(line, []).append(instruction)
                seen_lines.add(line)
    optimized_operations = _optimized_mask_operations(
        disassembly, functions, source_name, metadata["target"]["platform"], line_addresses,
    ) if family in {"gcc", "clang"} else {}
    optimized_by_line = {line: proof for (_, line), proof in optimized_operations.items()}
    controls = {
        control["line"]: control
        for report in functions.values()
        for control in report["controls"]
    }
    secret_lines = {line for report in functions.values() for line in report["secret_lines"]}
    sensitive_functions = set(REQUIRED_FUNCTIONS.get(module, set()))
    sensitive_functions.update(name for name, report in functions.items() if report["secret_lines"] or report["required_cleanup_lines"])
    function_evidence: dict[str, object] = {}
    for name in sorted(sensitive_functions):
        address = disassembly.resolve(name)
        inline_mode = False
        explicit_inline = []
        necessary_coverage = []
        if address is None and family in {"gcc", "clang"}:
            candidates = _inline_instructions(disassembly, name, source_name, functions.get(name))
            explicit_inline = [
                item for item in candidates
                if len(item.frames) > 1 and any(frame.function == name and _same_source(frame.file, source_name) for frame in item.frames)
            ]
            necessary = set(functions.get(name, {}).get("secret_lines", [])) | set(functions.get(name, {}).get("required_cleanup_lines", []))
            necessary_coverage = sorted({
                line for item in candidates for _, line, _ in _instruction_locations(item)
                if line in necessary
            })
            if candidates and (explicit_inline or necessary_coverage):
                instructions = candidates
                inline_mode = True
            else:
                violations.append(_machine_violation("missing_critical_function", "no independent symbol, explicit inline frames, or necessary C-range operation coverage", name))
                continue
        elif address is None:
            violations.append(_machine_violation("missing_critical_function", "no parseable machine-code symbol", name))
            continue
        else:
            instructions = _function_instructions(disassembly, name)
        if not instructions:
            violations.append(_machine_violation("empty_critical_function", "symbol has no parseable instructions", name))
            continue
        mapped = [item for item in instructions if any(_same_source(filename, source_name) and line for filename, line, _ in _instruction_locations(item))]
        if not mapped:
            violations.append(_machine_violation("sensitive_function_unmapped", "no instruction maps to the bound C source", name))
        function_evidence[name] = {
            "address": f"{address:#x}" if address is not None else None,
            "mode": "inline-evidence" if inline_mode else "independent-symbol",
            "instruction_count": len(instructions),
            "source_lines": sorted({line for item in mapped for _, line, _ in _instruction_locations(item) if line}),
            "explicit_inline_addresses": [f"{item.address:#x}" for item in explicit_inline],
            "necessary_source_coverage": necessary_coverage,
        }
    division_evidence, division_violations = _audit_divisions(
        disassembly, functions, sensitive_functions, source_name, metadata["target"]["platform"],
    )
    violations.extend(division_violations)
    required_lines = {line for report in functions.values() for line in report["required_cleanup_lines"]}
    for name, report in functions.items():
        for call in report["secure_zero_calls"]:
            if call["target"] in REQUIRED_ZERO_TARGETS.get(name, set()):
                required_lines.add(call["line"])
        if module == "_pke_native" and name in {"native_select", "native_finish"}:
            required_lines.update(call["line"] for call in report["internal_calls"] if call["callee"] in {"derive_kdf", "shake_read", "ct_mask"})
    required_lines.update(
        violation["line"] for violation in source["violations"]
        if violation["kind"] in {"secret_condition", "secret_index"} and violation["line"]
    )
    if family in {"gcc", "clang"}:
        native_dwarf = _load_dwarf()

        dwarf_needed = []
        for name, report in functions.items():
            required_targets = REQUIRED_ZERO_TARGETS.get(name, set())
            seen_calls = set()
            for call in report["secure_zero_calls"]:
                key = (call["line"], call["target"])
                if key in seen_calls:
                    continue
                seen_calls.add(key)
                if (
                    _source_cleanup_complete(call)
                    and (call["required"] or call["target"] in required_targets)
                    and not line_addresses.get(call["line"])
                ):
                    dwarf_needed.append((name, call))
        dwarf_proofs, dwarf_evidence = native_dwarf.collect(
            disassembly, functions, source_name, dwarf_needed, metadata, binary, directory,
        )
        dwarf_by_line = {}
        for (_, line, _), proof in dwarf_proofs.items():
            dwarf_by_line.setdefault(line, []).append(proof)
    else:
        dwarf_proofs = {}
        dwarf_evidence = {"available": False, "required": [], "passed": True}
        dwarf_by_line = {}
    line_map: dict[str, dict[str, object]] = {}
    for line in sorted(secret_lines | required_lines):
        addresses = line_addresses.get(line, [])
        exact_addresses = [
            item for item in addresses
            if any(_same_source(filename, source_name) and candidate_line == line for filename, candidate_line, _ in _instruction_locations(item))
        ]
        entry: dict[str, object] = {
            "exact": bool(exact_addresses),
            "addresses": [f"{item.address:#x}" for item in addresses],
        }
        if line in optimized_by_line:
            entry["optimized_operation"] = optimized_by_line[line]
        if line in optimized_by_line and not exact_addresses:
            entry["mapping"] = "optimized-mask-arithmetic"
        elif not addresses and line not in required_lines:
            owners = [name for name, report in functions.items() if line in report["secret_lines"]]
            candidates = []
            for name in owners:
                instructions = _inline_instructions(disassembly, name, source_name, functions[name]) if family in {"gcc", "clang"} else _function_instructions(disassembly, name)
                for item in instructions:
                    for filename, candidate_line, _ in _instruction_locations(item):
                        if _same_source(filename, source_name) and candidate_line:
                            candidates.append((item, candidate_line))
            if candidates:
                nearest, nearest_line = min(candidates, key=lambda item: (abs(item[1] - line), item[0].address))
                entry.update({
                    "mapping": "nearest-in-function",
                    "nearest_address": f"{nearest.address:#x}",
                    "nearest_source_line": nearest_line,
                })
            else:
                entry["mapping"] = "unmapped"
                violations.append(_machine_violation("unmapped_secret_data_line", "no instruction in the sensitive function maps to the bound C source", line=line))
        elif exact_addresses:
            entry["mapping"] = "exact"
        elif line in required_lines and line in dwarf_by_line:
            proofs = dwarf_by_line[line]
            entry["mapping"] = "DWARF-stack-cleanup"
            entry["addresses"] = sorted({address for proof in proofs for address in proof["addresses"]})
            entry["dwarf_stack_cleanup"] = proofs
        elif line in required_lines:
            entry["mapping"] = "unmapped-required"
            violations.append(_machine_violation("unmapped_sensitive_source_line", "no actual instruction maps to this required cleanup/control/call line", line=line))
        line_map[str(line)] = entry
    public_machine_lines = {line for report in functions.values() for line in report["public_machine_lines"]}
    public_memory_lines = {line for report in functions.values() for line in report.get("public_memory_lines", [])}
    public_loops = [(name, loop) for name, report in functions.items() for loop in report["public_loops"]]
    instruction_addresses = {item.address: item for item in disassembly.instructions}
    instruction_indices = {item.address: index for index, item in enumerate(disassembly.instructions)}
    branch_evidence: list[dict[str, object]] = []
    for instruction in disassembly.instructions:
        outer_canonical = next((name for name in sensitive_functions if instruction.function == name or instruction.function.startswith(name + ".")), None)
        frame_canonical = next((frame.function for frame in instruction.frames if frame.function in sensitive_functions), None) if family in {"gcc", "clang"} else None
        canonical = frame_canonical or outer_canonical
        if canonical is None or not _conditional(instruction, metadata["target"]["platform"]):
            continue
        evidence: dict[str, object] = {
            "function": canonical,
            "address": f"{instruction.address:#x}",
            "mnemonic": instruction.mnemonic,
            "source": instruction.file,
            "line": instruction.line,
            "call_source": instruction.call_file,
            "call_line": instruction.call_line,
            "inline_frames": [
                {"function": frame.function, "file": frame.file, "line": frame.line}
                for frame in instruction.frames
            ],
        }
        if instruction.line is None:
            evidence["classification"] = "unmapped"
            violations.append(_machine_violation("unmapped_sensitive_branch", instruction.raw, canonical, address=instruction.address))
        elif instruction.file and Path(instruction.file).name.lower() != source_name:
            python_headers = {"python.h", "object.h", "bytesobject.h", "refcount.h", "pyport.h", "pymacro.h", "pyatomic.h", "pyatomic_msvc.h"}
            header = Path(instruction.file).name.lower()
            frame_public_validation = any(frame.function in {"get_bytes", "parse_match", "PyBytes_AS_STRING", "PyBytes_GET_SIZE", "Py_SIZE", "PyBytes_Check"} for frame in instruction.frames)
            external_target = instruction_addresses.get(_branch_target(instruction))
            if family in {"gcc", "clang"} and _public_cpython_assert(instruction, external_target, disassembly):
                evidence["classification"] = "public_cpython_type_assertion"
                evidence["target"] = f"{external_target.address:#x}"
            elif family in {"gcc", "clang"} and _public_cpython_refcount(
                instruction,
                disassembly,
                functions.get(canonical),
                metadata["target"].get("gil_disabled") is True,
            ):
                evidence["classification"] = "public_cpython_refcount"
            elif (canonical in {"get_bytes", "parse_match"} or frame_public_validation or instruction.call_line in public_machine_lines) and header in python_headers:
                evidence["classification"] = "public_python_handle_validation"
            elif family in {"gcc", "clang"} and instruction.call_line in public_memory_lines and header in {"string.h", "string_fortified.h"}:
                evidence["classification"] = "public_memory_length_validation"
            else:
                evidence["classification"] = "unclassified_external_line"
                violations.append(_machine_violation("unclassified_sensitive_branch", instruction.raw, canonical, instruction.line, instruction.address))
        else:
            control = controls.get(instruction.line)
            source_owner = next((name for name, function in functions.items() if function["line"] <= instruction.line <= function["end_line"]), canonical)
            target = _branch_target(instruction)
            target_instruction = instruction_addresses.get(target) if target is not None else None
            outer_owner = next((name for name, function in functions.items() if instruction.call_line and function["line"] <= instruction.call_line <= function["end_line"]), source_owner)
            frame_owners = {frame.function for frame in instruction.frames if frame.function in functions} if family in {"gcc", "clang"} else set()
            candidate_loops = [loop for name, loop in public_loops if name in {source_owner, outer_owner, *frame_owners}]
            target_lines = {target_instruction.line, target_instruction.call_line} if target_instruction else set()
            branch_lines = {instruction.line, instruction.call_line}

            def in_loop(loop: dict[str, object], line: int | None) -> bool:
                return line is not None and (line == loop["condition_line"] or loop["body_start"] <= line <= loop["body_end"])

            def associated(loop: dict[str, object]) -> bool:
                return (
                    any(in_loop(loop, line) for line in branch_lines | target_lines)
                    or any(line is not None and line <= loop["condition_line"] <= line + 6 for line in branch_lines)
                )

            index = instruction_indices[instruction.address]
            aarch64 = metadata["target"]["platform"] == "linux-aarch64"
            nearby = [item for item in disassembly.instructions[max(0, index - (64 if aarch64 else 12)):index] if item.function == instruction.function]
            previous = _branch_previous(nearby, metadata["target"]["platform"])
            comparison = previous is not None and previous.mnemonic in ({"cmp", "subs"} if aarch64 else {"cmp", "test"})
            address_mnemonics = {"adr", "adrp"} if aarch64 else {"lea"}
            address_calculations = sum(item.mnemonic in address_mnemonics for item in nearby)
            loop = None
            if target is not None and target < instruction.address and target_instruction:
                loop = next((loop for loop in candidate_loops if in_loop(loop, target_instruction.line) or in_loop(loop, target_instruction.call_line)), None)
                if loop is None and previous and previous.mnemonic in {"add", "sub", "inc", "dec"}:
                    loop = next((loop for loop in candidate_loops if associated(loop)), None)
            loop_backedge = loop is not None
            guard_loop = next((loop for loop in candidate_loops if associated(loop) and target_instruction and (in_loop(loop, target_instruction.line) or in_loop(loop, target_instruction.call_line))), None)
            loop_guard = comparison and guard_loop is not None
            alias_loop = next((loop for loop in candidate_loops if associated(loop)), None)
            alias_guard = comparison and target_instruction is not None and address_calculations >= 1 and alias_loop is not None
            if family in {"gcc", "clang"}:
                if metadata["target"]["platform"] == "linux-aarch64" and _aarch64_stack_protector_branch(
                    instruction, target_instruction, nearby, disassembly
                ):
                    evidence["classification"] = "compiler_stack_protector"
                    evidence["target"] = f"{target:#x}"
                elif _stack_probe_branch(instruction, target_instruction, previous, functions.get(canonical), disassembly):
                    evidence["classification"] = "compiler_stack_probe"
                    evidence["target"] = f"{target:#x}"
                elif _stack_protector_branch(instruction, target_instruction, nearby):
                    evidence["classification"] = "compiler_stack_protector"
                    evidence["target"] = f"{target:#x}"
                elif control and control["public"]:
                    evidence["classification"] = "explicit_public_validation" if control["explicitly_allowed"] else "public_source_control"
                elif control:
                    evidence["classification"] = "secret_source_control"
                    violations.append(_machine_violation("machine_secret_branch", control["expression"], canonical, instruction.line, instruction.address))
                elif instruction.line in public_machine_lines:
                    evidence["classification"] = "public_secure_zero_length_or_python_handle"
                else:
                    classification, selected_loop = _linux_branch_classification(
                        instruction, target_instruction, previous, nearby, candidate_loops,
                        disassembly, source_name, instruction.line in secret_lines,
                        metadata["target"]["platform"],
                    )
                    evidence["classification"] = classification
                    if selected_loop:
                        evidence["loop_condition_line"] = selected_loop["condition_line"]
                        evidence["loop_condition"] = selected_loop["condition"]
                    if target is not None:
                        evidence["target"] = f"{target:#x}"
                    evidence["nearby_lea_count"] = address_calculations
                    if classification == "branch_on_secret_data_line":
                        violations.append(_machine_violation("machine_branch_on_secret_data", instruction.raw, canonical, instruction.line, instruction.address))
                    elif classification == "unclassified_source_branch":
                        violations.append(_machine_violation("unclassified_source_branch", instruction.raw, canonical, instruction.line, instruction.address))
            else:
                if control and control["public"]:
                    evidence["classification"] = "explicit_public_validation" if control["explicitly_allowed"] else "public_source_control"
                elif control:
                    evidence["classification"] = "secret_source_control"
                    violations.append(_machine_violation("machine_secret_branch", control["expression"], canonical, instruction.line, instruction.address))
                elif instruction.line in public_machine_lines:
                    evidence["classification"] = "public_secure_zero_length_or_python_handle"
                elif loop_backedge:
                    evidence["classification"] = "fixed_public_loop_backedge"
                    evidence["loop_condition_line"] = loop["condition_line"]
                    evidence["target"] = f"{target:#x}"
                elif loop_guard or alias_guard:
                    selected_loop = guard_loop if loop_guard else alias_loop
                    evidence["classification"] = "fixed_public_loop_alias_guard" if alias_guard else "fixed_public_loop_control_guard"
                    evidence["loop_condition_line"] = selected_loop["condition_line"]
                    evidence["target"] = f"{target:#x}"
                    evidence["nearby_lea_count"] = address_calculations
                elif instruction.line in secret_lines:
                    evidence["classification"] = "branch_on_secret_data_line"
                    violations.append(_machine_violation("machine_branch_on_secret_data", instruction.raw, canonical, instruction.line, instruction.address))
                else:
                    evidence["classification"] = "unclassified_source_branch"
                    violations.append(_machine_violation("unclassified_source_branch", instruction.raw, canonical, instruction.line, instruction.address))
        branch_evidence.append(evidence)
    for violation in source["violations"]:
        if violation["kind"] != "secret_index":
            continue
        addresses = line_addresses.get(violation["line"], [])
        if addresses:
            violations.append(_machine_violation("machine_mapped_secret_index", f"secret index has {len(addresses)} mapped native instructions", violation["function"], violation["line"], addresses[0].address))
    zero_start = disassembly.resolve("secure_zero")
    zero_body = _function_instructions(disassembly, "secure_zero")
    zero_body_proof = _secure_zero_body_proof(
        disassembly, metadata["target"]["platform"], source_name, functions.get("secure_zero", {}),
    )
    zero_body_has_store = bool(zero_body_proof["zero_store_addresses"])
    zero_body_verified = zero_start is not None and zero_body_proof["passed"] is True
    if zero_start is not None and not zero_body_has_store:
        violations.append(_machine_violation("secure_zero_store_missing", "secure_zero symbol exists but no explicit zero store was parsed", "secure_zero"))
    if zero_start is not None and not zero_body_verified:
        violations.append(_machine_violation("secure_zero_normal_exit_coverage_unproven", "independent secure_zero does not have verified zero-store coverage of every normal return", "secure_zero"))
    zero_evidence: list[dict[str, object]] = []
    for name, report in functions.items():
        required_targets = REQUIRED_ZERO_TARGETS.get(name, set())
        unique_calls = {}
        for call in report["secure_zero_calls"]:
            if call["required"] or call["target"] in required_targets:
                unique_calls[(call["line"], call["target"])] = call
        for call in unique_calls.values():
            addresses = line_addresses.get(call["line"], [])
            source_complete = _source_cleanup_complete(call)
            direct = False
            inline = False
            inline_methods = []
            inline_coverage = []
            direct_argument_checks = []
            if source_complete:
                for instruction in addresses:
                    target, _ = _call_target(instruction, disassembly)
                    if target is not None and zero_start is not None and target == zero_start:
                        arguments = _direct_call_arguments(
                            disassembly, instruction, metadata["target"]["platform"],
                            call.get("length_evidence", {}).get("expected_bytes"),
                        )
                        direct_argument_checks.append({"address": f"{instruction.address:#x}", **arguments})
                        if zero_body_verified and arguments["passed"]:
                            direct = True
                    if family in {"gcc", "clang"}:
                        method = _inline_zero_method(
                            disassembly, instruction, name, call["line"], functions,
                            source_name, metadata["target"]["platform"],
                        )
                        zero = method is not None
                    elif metadata["target"]["platform"] == "win-amd64":
                        loop_proof = _msvc_inline_zero_loop(disassembly, instruction, name, call, source_name)
                        if loop_proof is not None:
                            inline_coverage.append(loop_proof)
                            zero = loop_proof["passed"]
                            method = f"msvc-fixed-count-zero-loop;bytes={loop_proof['expected_bytes']}" if zero else "unproven-msvc-zero-loop"
                        else:
                            zero, method = _context_zero_store(disassembly, instruction, metadata["target"]["platform"])
                    else:
                        zero, method = _context_zero_store(disassembly, instruction, metadata["target"]["platform"])
                    if zero:
                        inline = True
                        inline_methods.append({"address": f"{instruction.address:#x}", "method": method})
            dwarf_proof = dwarf_proofs.get((name, call["line"], call["target"])) if source_complete else None
            passed = source_complete and (direct or inline or bool(dwarf_proof and dwarf_proof["passed"]))
            evidence = {
                "function": name,
                "line": call["line"],
                "target": call["target"],
                "addresses": [f"{item.address:#x}" for item in addresses] if addresses else dwarf_proof["addresses"] if dwarf_proof else [],
                "source_cleanup_complete": source_complete,
                "source_length_evidence": call.get("length_evidence"),
                "direct_call_to_verified_zero_body": direct,
                "direct_body_passed": zero_body_verified,
                "direct_argument_evidence": direct_argument_checks,
                "inline_zero_store": inline,
                "inline_evidence": inline_methods,
                "inline_coverage": inline_coverage,
                "dwarf_stack_cleanup": dwarf_proof,
                "passed": passed,
            }
            zero_evidence.append(evidence)
            if not source_complete:
                detail = call.get("length_evidence", {}).get("detail", "missing source length proof")
                violations.append(_machine_violation("secure_zero_source_length_unproven", str(detail), name, call["line"]))
            elif not passed:
                violations.append(_machine_violation("secure_zero_not_confirmed", "required cleanup has no verified direct call arguments and normal-exit body coverage, inline zero store, or bound DWARF stack coverage", name, call["line"]))
    critical_evidence: list[dict[str, object]] = []
    if module == "_pke_native":
        for caller, callee, require_call in (
            ("native_finish", "derive_kdf", True),
            ("native_finish", "shake_read", True),
            ("native_finish", "ct_mask", False),
            ("native_select", "ct_mask", False),
        ):
            report = functions.get(caller)
            calls = [call for call in report["internal_calls"] if call["callee"] == callee] if report else []
            if callee == "shake_read":
                calls = [call for call in calls if len(call["targets"]) > 1 and call["targets"][1] == "reject_key"]
            if not calls:
                violations.append(_machine_violation("missing_critical_call_site", f"{caller} -> {callee}", caller))
                continue
            for call in calls:
                addresses = line_addresses.get(call["line"], [])
                expected = disassembly.resolve(callee)
                direct = any((target := _call_target(item, disassembly))[0] is not None and expected is not None and target[0] == expected for item in addresses)
                callee_report = functions.get(callee, {})
                if family in {"gcc", "clang"}:
                    inline_lines, secret_coverage = _critical_inline_coverage(
                        addresses, caller, call["line"], callee, functions, source_name,
                    )
                    mapped_inline = bool(secret_coverage)
                else:
                    inline_lines = sorted({
                        item.line for item in addresses
                        if item.file and Path(item.file).name.lower() == source_name and item.line
                        and callee_report.get("line", 0) <= item.line <= callee_report.get("end_line", -1)
                    })
                    secret_coverage = sorted(set(inline_lines) & set(callee_report.get("secret_lines", [])))
                    mapped_inline = bool(inline_lines) and (not require_call or bool(secret_coverage))
                optimized = optimized_operations.get((caller, call["line"]))
                coverage_addresses = {f"{item.address:#x}" for item in addresses}
                if optimized and optimized.get("operation_address"):
                    coverage_addresses.add(optimized["operation_address"])
                passed = bool(coverage_addresses) and (direct or mapped_inline or bool(optimized and optimized["passed"]))
                critical_evidence.append({
                    "caller": caller, "callee": callee, "line": call["line"],
                    "addresses": sorted(coverage_addresses),
                    "direct": direct, "mapped_inline_or_arithmetic": mapped_inline,
                    "optimized_arithmetic": optimized,
                    "inline_callee_lines": inline_lines, "inline_secret_data_coverage": secret_coverage,
                    "passed": passed,
                })
                if not passed:
                    violations.append(_machine_violation("critical_machine_call_unresolved", f"{caller} -> {callee} has no verified target", caller, call["line"]))
    if sha256(binary.read_bytes()) != actual_hash:
        violations.append(_machine_violation("binary_changed_during_audit", "loaded binary hash changed during disassembly"))
    return {
        "module": module,
        "passed": not violations,
        "binary": {"path": str(binary), "sha256": actual_hash, "header": header},
        "architecture": {"passed": architecture_matches, "expected": expected_architecture, "disassembler": disassembly.architecture},
        "tool": {
            "path": str(tool_path),
            "version": _json_command(version),
            "commands": [_brief_command(record) for record in commands],
            "diagnostic": diagnostic,
            "compiler_argv": argv,
            "addr2line": addr2line_evidence,
        },
        "symbols": symbol_evidence,
        "functions": function_evidence,
        "source_line_map": line_map,
        "conditional_branches": branch_evidence,
        "division_evidence": division_evidence,
        "secure_zero_body_evidence": zero_body_proof,
        "secure_zero_evidence": zero_evidence,
        "dwarf_stack_cleanup": dwarf_evidence,
        "critical_call_evidence": critical_evidence,
        "imports": sorted(disassembly.imports),
        "violations": violations,
    }


def _audit_machine_safe(module: str, metadata: dict[str, object], source: dict[str, object], archive: Path, directory: Path) -> dict[str, object]:
    try:
        return _audit_machine(module, metadata, source, archive, directory)
    except Exception as error:
        return {
            "module": module,
            "passed": False,
            "binary": {"path": metadata.get("loaded_binary", {}).get("path"), "sha256": metadata.get("loaded_binary", {}).get("sha256")},
            "violations": [_machine_violation("machine_audit_error", f"{type(error).__name__}: {error}")],
        }


def _base_report(archive: Path) -> dict[str, object]:
    return {
        "schema": "vcb-native-audit-v1",
        "passed": False,
        "tool": {
            "path": "analysis/native_audit.py",
            "sha256": sha256(Path(__file__).read_bytes()),
        },
        "artifacts": {},
        "source_analysis": {},
        "machine_code": {},
        "provenance": {
            "passed": False,
            "archive": {"path": str(archive), "sha256": None},
            "archive_parent": str(archive.parent),
            "modules": {},
            "violations": [],
        },
        "limitations": list(LIMITATIONS),
        "errors": [],
    }


def _provenance_violation(report: dict[str, object], detail: str, module: str | None = None) -> None:
    violation: dict[str, object] = {"kind": "provenance_error", "detail": detail}
    if module:
        violation["module"] = module
    report["provenance"]["violations"].append(violation)
    report["provenance"]["passed"] = False


def _verified_loaded_binary(
    module: str,
    loaded: object,
    metadata: dict[str, object],
    runtime_target: dict[str, object],
) -> tuple[Path, str]:
    loaded_record = metadata.get("loaded_binary")
    manifest = metadata.get("binary")
    target = metadata.get("target")
    source = metadata.get("source")
    if metadata.get("module") != module or getattr(loaded, "__name__", None) != f"vcb_kem.{module}":
        raise RuntimeError("loaded module identity differs from the requested native module")
    if not all(isinstance(value, dict) for value in (loaded_record, manifest, target, source)):
        raise RuntimeError("native metadata lacks loaded binary, manifest, target, or source bindings")
    if loaded_record.get("source") != "verified-per-user-copy":
        raise RuntimeError("loaded native module is not a verified per-user copy")
    if target != runtime_target:
        raise RuntimeError("manifest target differs from the actual native runtime target")
    if source.get("name") != f"{module}.c" or source.get("path") != f"src/vcb_kem/{module}.c":
        raise RuntimeError("manifest module/source identity mismatch")
    expected_filename = f"{module}{target.get('ext_suffix', '')}"
    if manifest.get("filename") != expected_filename:
        raise RuntimeError("manifest binary filename does not match module/target")
    module_file = Path(getattr(loaded, "__file__")).resolve()
    binary = Path(loaded_record["path"]).resolve()
    if module_file != binary or binary.name != expected_filename:
        raise RuntimeError("module.__file__ does not match the manifest-named loaded binary")
    actual = sha256(binary.read_bytes())
    if (
        manifest.get("sha256") != loaded_record.get("sha256")
        or actual != manifest.get("sha256")
        or actual != loaded_record.get("sha256")
    ):
        raise RuntimeError("actual loaded hash differs from native_metadata/manifest")
    return binary, actual


def run_audit(archive: Path, disassembly_directory: Path) -> dict[str, object]:
    archive = archive.resolve()
    disassembly_directory = disassembly_directory.resolve()
    report = _base_report(archive)
    report["provenance"]["passed"] = True
    try:
        if not archive.is_file():
            raise RuntimeError(f"release archive is missing: {archive}")
        archive_hash = sha256(archive.read_bytes())
        report["provenance"]["archive"]["sha256"] = archive_hash
        if any(name == "vcb_kem" or name.startswith("vcb_kem.") for name in sys.modules):
            raise RuntimeError("native audit requires a cold process with no vcb_kem module already imported")
        sys.path.insert(0, str(archive))
        from vcb_kem import _native, bch, pke
        import vcb_kem

        loader_archive = getattr(vcb_kem.__loader__, "archive", None)
        if loader_archive is None or Path(loader_archive).resolve() != archive:
            raise RuntimeError(f"vcb_kem was not imported from the requested archive: {loader_archive}")
        wrappers = {"_bch_native": bch, "_pke_native": pke}
        metadata_by_module: dict[str, dict[str, object]] = {}
        for module, wrapper in wrappers.items():
            try:
                loaded = wrapper._native_module()
                metadata = _native.native_metadata(loaded)
                _, actual = _verified_loaded_binary(module, loaded, metadata, _native.runtime_target())
                metadata_by_module[module] = metadata
                report["artifacts"][module] = actual
                report["provenance"]["modules"][module] = metadata
            except Exception as error:
                _provenance_violation(report, f"{type(error).__name__}: {error}", module)
    except Exception as error:
        metadata_by_module = locals().get("metadata_by_module", {})
        _provenance_violation(report, f"{type(error).__name__}: {error}")
        report["errors"].append(str(error))
    for module in MODULES:
        metadata = metadata_by_module.get(module)
        source_path = ROOT / "src" / "vcb_kem" / f"{module}.c"
        try:
            source_bytes = source_path.read_bytes()
            source_hash = sha256(source_bytes)
            source_report = analyze_source(
                source_bytes.decode("utf-8"), module,
                pointer_bits=metadata["target"].get("pointer_bits") if metadata else None,
            )
            source_report.update({"path": str(source_path), "sha256": source_hash})
            if metadata is None:
                source_report["passed"] = False
                source_report["violations"].append(CModel._violation("missing_provenance", module, 0, "cannot bind source without verified native_metadata"))
            elif source_hash != metadata["source"]["sha256"]:
                source_report["passed"] = False
                source_report["violations"].append(CModel._violation("workspace_source_hash_mismatch", module, 0, f"workspace {source_hash} != manifest {metadata['source']['sha256']}"))
        except Exception as error:
            source_report = {
                "module": module,
                "passed": False,
                "path": str(source_path),
                "functions": {},
                "violations": [CModel._violation("source_audit_error", module, 0, f"{type(error).__name__}: {error}")],
                "focused_checks": [],
            }
        report["source_analysis"][module] = source_report
        if metadata is None:
            report["machine_code"][module] = {
                "module": module,
                "passed": False,
                "violations": [_machine_violation("missing_provenance", "verified loaded artifact is unavailable")],
            }
        else:
            report["machine_code"][module] = _audit_machine_safe(module, metadata, source_report, archive, disassembly_directory)
    archive_record = report["provenance"]["archive"]
    if archive_record["sha256"] and sha256(archive.read_bytes()) != archive_record["sha256"]:
        _provenance_violation(report, "archive changed during audit")
    report["passed"] = bool(
        report["provenance"]["passed"]
        and len(report["artifacts"]) == len(MODULES)
        and all(report["source_analysis"][module]["passed"] for module in MODULES)
        and all(report["machine_code"][module]["passed"] for module in MODULES)
    )
    return report


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description="Audit release-native secret-tainted control flow without rebuilding")
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--disassembly-dir", type=Path, required=True)
    arguments = parser.parse_args(argv)
    try:
        report = run_audit(arguments.archive, arguments.disassembly_dir)
    except Exception as error:
        report = _base_report(arguments.archive.resolve())
        report["errors"].append(f"fatal audit error: {type(error).__name__}: {error}")
        report["provenance"]["violations"].append({"kind": "fatal_audit_error", "detail": str(error)})
    _atomic_json(arguments.output.resolve(), report)
    summary = {
        "passed": report["passed"],
        "output": str(arguments.output.resolve()),
        "artifacts": report["artifacts"],
        "source_violations": {name: len(report["source_analysis"].get(name, {}).get("violations", [])) for name in MODULES},
        "machine_violations": {name: len(report["machine_code"].get(name, {}).get("violations", [])) for name in MODULES},
    }
    print(json.dumps(summary, ensure_ascii=False, allow_nan=False))
    if not report["passed"]:
        parser.exit(1, "native audit failed; inspect the complete JSON report\n")


if __name__ == "__main__":
    main()
