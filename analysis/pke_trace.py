"""Trace public diagnostic inputs through extracted C kernels, ring.py and Lean."""

from __future__ import annotations

import hashlib
import inspect
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from scripts import build_native, verify_qrom
from vcb_kem import codec, ring

ROOT = Path(__file__).resolve().parents[1]
PKE = ROOT / "formal/PKE.lean"
C_SOURCE = ROOT / "src/vcb_kem/_pke_native.c"
N, Q = 256, 3329


def vectors():
    # Impulses crossing X^256, a large wrapped accumulator, dense coefficients.
    return [
        ([0] * 255 + [1], [0, 1] + [0] * 254),
        ([0] * N, [Q - 1] * N),
        ([(i * i * 127 + 19) % Q for i in range(N)],
         [(i * 173 + 3328) % Q for i in range(N)]),
        ([Q - 1] * N, [Q - 1 - i % 3 for i in range(N)]),
    ]


def _region(text, start, end):
    if text.count(start) != 1 or text.count(end) != 1:
        raise ValueError(f"ambiguous C region {start}")
    a = text.index(start)
    return text[a:text.index(end, a)]


def instrument(text):
    """Copy complete arithmetic functions and insert observers after stores."""
    parts = ["#include <stdio.h>\n#include <stdint.h>\n#include <string.h>\n",
             _region(text, "#define N ", "#define SHA3_RATE "),
             _region(text, "typedef uint16_t Poly", "typedef struct {"),
             _region(text, "static const uint16_t zetas", "static uint8_t gf_exp"),
             _region(text, "static uint32_t ct_lte(", "static uint8_t gf_multiply("),
             _region(text, "static uint32_t reduce_once_q(", "static void sample_poly("),
             _region(text, "static void dot_prefix(", "static uint16_t symbol_level(")]
    code = "\n".join(parts)
    stores = [
        ("output[offset], product\n                );", "F", "offset + length, zeta, product, output[offset + length]"),
        ("output[offset] = modular_add(output[offset], product);", "f", "offset, output[offset]"),
        ("previous, output[offset + length]\n                );", "I", "offset, zeta, difference, output[offset]"),
        ("output[offset + length] = reduce_q(zeta * difference);", "i", "offset + length, output[offset + length]"),
        ("output[index] = reduce_q(3303u * output[index]);", "S", "index, output[index]"),
        ("output[index] = modular_add(first, second);", "M", "index, factor, output[index]"),
        ("output[index + 1u] = reduce_q(a0 * b1 + a1 * b0);", "m", "index + 1u, output[index + 1u]"),
        ("+ (uint32_t)left[row][1] * right[row][0];", "D", "1u, c0, c1"),
        ("c1 += neg * right[row][N + 1u - i];", "D", "i, c0, c1"),
    ]
    for marker, tag, operands in stores:
        if code.count(marker) != 1:
            raise ValueError(f"missing or duplicated {tag} store: {marker}")
        args = operands.split(", ")
        fmt = tag + " %u" * len(args)
        values = ", ".join(f"(unsigned)({arg})" for arg in args)
        guard = "if (row == 0) " if tag == "D" else ""
        code = code.replace(marker, marker + f'\n{guard}printf("{fmt}\\n", {values});')
    return code + DRIVER


DRIVER = r"""
int main(void) {
    unsigned count, x, i, j;
    if (scanf("%u", &count) != 1) return 1;
    for (x = 0; x < count; x++) {
        Vector a = {0}, b = {0};
        Poly u, v, w, product;
        uint16_t dot[2];
        for (j = 0; j < 2; j++) {
            for (i = 0; i < N; i++) {
                unsigned coeff;
                if (scanf("%u", &coeff) != 1 || coeff >= Q) return 2;
                (j ? b : a)[0][i] = (uint16_t)coeff;
            }
        }
        ntt(u, a[0]);
        ntt(v, b[0]);
        multiply_ntt(w, u, v);
        intt(product, w);
        dot_prefix(dot, a, b);
        if (product[0] != dot[0] || product[1] != dot[1]) return 3;
        printf("R %u %u\n", (unsigned)dot[0], (unsigned)dot[1]);
    }
    for (i = 0; i < 2 * Q; ++i)
        if (reduce_once_q(i) != i % Q) return 4;
    for (i = 0; i < Q; ++i)
        for (j = 0; j < Q; ++j)
            if (modular_add(i,j) != (i+j)%Q || modular_subtract(i,j) != (i+Q-j)%Q)
                return 5;
    /* Check both sides of every quotient boundary and the final partial interval. */
    for (uint64_t a = 0; a <= UINT32_MAX; a += Q) {
        uint32_t lo = (uint32_t)a;
        uint32_t hi = (uint32_t)(a+Q-1 > UINT32_MAX ? UINT32_MAX : a+Q-1);
        if (reduce_q(lo) != lo%Q || quotient_q(lo) != lo/Q ||
            reduce_q(hi) != hi%Q || quotient_q(hi) != hi/Q) return 6;
    }
    for (j = 8; j <= 11; j += 3) {
        for (i = 0; i < Q; ++i)
            printf("C %u %u %u\n", j, i, (unsigned)compress(i,j));
        for (i = 0; i < (1u<<j); ++i)
            printf("U %u %u %u\n", j, i, (unsigned)decompress(i,j));
    }
    uint16_t u[K*N], unpacked[K*N];
    uint8_t buf[U_BYTES];
    for (j = 0; j < 2048; ++j) {
        for (i = 0; i < K*N; ++i) u[i] = (uint16_t)((j+131*i)&2047);
        pack11(buf,u);
        unpack11(unpacked,buf);
        if (memcmp(u,unpacked,sizeof(u))) return 7;
        if (j == 0) {
            for (i = 0; i < U_BYTES; ++i) printf("P %u %u\n",i,(unsigned)buf[i]);
            for (i = 0; i < K*N; ++i) printf("W %u %u\n",i,(unsigned)unpacked[i]);
        }
    }
    for (i = 0; i < Q*Q; i += N/2) {
        Poly p, decoded;
        for (j = 0; j < N/2; ++j) {
            /* Pad the final partial group with the canonical pair (0,0). */
            unsigned pair = i + j < Q*Q ? i + j : 0;
            p[2*j] = (uint16_t)(pair/Q);
            p[2*j+1] = (uint16_t)(pair%Q);
        }
        pack_poly12(buf,p);
        unpack_poly12(decoded,buf);
        if (memcmp(decoded,p,sizeof(p))) return 9;
        for (j = 0; j < N/2; ++j) {
            unsigned raw = buf[3*j] + 256u*buf[3*j+1] + 65536u*buf[3*j+2];
            if (raw != p[2*j] + 4096u*p[2*j+1]) return 10;
        }
    }
    for (i = 0; i < 4096; ++i) {
        Poly p, decoded;
        for (j = 0; j < N; ++j) p[j] = (uint16_t)i;
        pack_poly12(buf,p);
        unpack_poly12(decoded,buf);
        if (memcmp(decoded,p,sizeof(p)) || validate_packed12(buf,1) != (i<Q)) return 8;
    }
    return 0;
}
"""


def _run(args, *, data=None, cwd=ROOT, env=None):
    proc = subprocess.run(args, input=data, capture_output=True, cwd=cwd, env=env,
                          text=True, encoding="utf8", errors="replace", timeout=180)
    if proc.returncode:
        raise RuntimeError(f"{args[0]} exited {proc.returncode}\n{proc.stderr[:2000]}\n{proc.stdout[:2000]}")
    return proc.stdout.splitlines()


def c_events(data):
    return compiled_events(instrument(C_SOURCE.read_text(encoding="utf8")), data)


def compiled_events(code, data):
    with tempfile.TemporaryDirectory(prefix="vcb-pke-") as tmp:
        directory = Path(tmp)
        (directory / "trace.c").write_text(code, encoding="utf8")
        if os.name == "nt":
            env = build_native._vs_environment(build_native.runtime_target())
            compiler = shutil.which("cl", path=build_native._path(env))
            _run([compiler, "/nologo", "/std:c11", "/Od", "/D_CRT_SECURE_NO_WARNINGS",
                  "trace.c", "/Fe:trace.exe"], cwd=directory, env=env)
            exe = directory / "trace.exe"
        else:
            _run(["cc", "-std=c11", "-O0", "trace.c", "-o", "trace"], cwd=directory)
            exe = directory / "trace"
        return _run([str(exe)], data=data, cwd=directory)


def lean_events(data, path=PKE, expected=verify_qrom.PKE_THEOREMS):
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    directory = Path(env.get("LOCALAPPDATA", "")) / "vcb-kem/proof-tools-v1"
    lean = directory / f"lean-{verify_qrom.LEAN}-windows/bin/lean.exe"
    exe = str(lean.resolve()) if os.name == "nt" and lean.is_file() else "lean"
    if f"version {verify_qrom.LEAN}," not in _run([exe, "--version"], cwd=PKE.parent, env=env)[0]:
        raise ValueError("unexpected Lean version")
    # Keep the BCH entry point disjoint from PKE.main in the combined model.
    with tempfile.TemporaryDirectory(prefix="vcb-lean-trace-") as tmp:
        if path.name == "BCH.lean":
            stub = Path(tmp) / "BCHTrace.lean"
            stub.write_bytes(path.read_bytes() + b"\ndef main := vcbBCHTraceMain\n")
            path = stub
        lines = _run([exe, "-DwarningAsError=true", "--run", str(path)],
                     data=data, cwd=PKE.parent, env=env)
    axioms = [line for line in lines if line.startswith("'VCB.")]
    verify_qrom.dependencies("\n".join(axioms), expected)
    return [line for line in lines if not line.startswith("'VCB.")]


def _observe(fn, args, lines):
    # A Python 'line' event precedes execution. Inspect each store at the next event.
    source, first = inspect.getsourcelines(fn)
    stores = {}
    for number, line in enumerate(source, first):
        match = re.fullmatch(r"\s*output\[(.+?)] = .+\s*", line)
        if match:
            stores[number] = match[1]
    if len(stores) != 2:
        raise ValueError(f"unexpected Python store sites in {fn.__name__}")
    pending = None

    def observe(frame, event, arg):
        nonlocal pending
        if frame.f_code is not fn.__code__:
            return None
        if pending is not None:
            d = frame.f_locals
            out = d["output"]
            if fn is ring.multiply_ntt:
                i = d["index"]
                if pending == "index":
                    lines.append(f"M {i} {d['factor'] % Q} {out[i]}")
                else:
                    lines.append(f"m {i+1} {out[i+1]}")
            else:
                i = d["j"]
                j = i + d["length"]
                if fn is ring.ntt:
                    if pending == "j + length":
                        lines.append(f"F {j} {d['zeta']} {d['product']} {out[j]}")
                    else:
                        lines.append(f"f {i} {out[i]}")
                elif pending == "j":
                    lines.append(f"I {i} {d['zeta']} {(out[j]-d['previous']) % Q} {out[i]}")
                else:
                    lines.append(f"i {j} {out[j]}")
        pending = stores.get(frame.f_lineno) if event == "line" else None
        return observe

    previous = sys.gettrace()
    try:
        sys.settrace(observe)
        return fn(*args)
    finally:
        sys.settrace(previous)


def python_events(cases):
    lines = []
    for x, y in cases:
        a = _observe(ring.ntt, (x,), lines)
        b = _observe(ring.ntt, (y,), lines)
        c = _observe(ring.multiply_ntt, (a, b), lines)
        result = _observe(ring.intt, (c,), lines)
        if result != ring.multiply_naive(x, y):
            raise ValueError("product differs from independent negacyclic convolution")
        lines.extend(f"S {i} {v}" for i, v in enumerate(result))
        # ring.py computes a full transform. The row accumulator is an independent
        # projection computed here, not a Python store observed in that transform.
        acc = [0, 0]
        for i, a in enumerate(x):
            for j in range(2):
                acc[j] += (a if i <= j else Q-a) * y[(j-i) % N]
            if i:
                lines.append(f"D {i} {acc[0]} {acc[1]}")
        lines.append(f"R {result[0]} {result[1]}")
    return lines


def compare(expected, observed, language):
    if len(observed) != len(expected):
        raise ValueError(f"{language}: expected {len(expected)} events, got {len(observed)}")
    for i, (a,b) in enumerate(zip(expected, observed, strict=True)):
        if a != b:
            raise ValueError(f"{language} mismatch at event {i}: expected {a!r}, got {b!r}")


def replay():
    cases = vectors()
    data = str(len(cases)) + "\n" + "".join(
        " ".join(map(str, p)) + "\n" for pair in cases for p in pair)
    expected = python_events(cases)
    native = c_events(data)
    compare(expected, native[:len(expected)], "instrumented C")
    extra = []
    for w in (8,11):
        extra.extend(f"C {w} {i} {codec.compress(i,w)}" for i in range(Q))
        extra.extend(f"U {w} {i} {codec.decompress(i,w)}" for i in range(1 << w))
    words = [(131 * i) % 2048 for i in range(1024)]
    packed = codec.pack_coefficients(words, 11)
    unpacked = codec.unpack_coefficients(packed, 11, 1024)
    if len(packed) != 1408 or unpacked != words:
        raise ValueError("invalid Python pack11 stream")
    extra.extend(f"P {i} {v}" for i, v in enumerate(packed))
    extra.extend(f"W {i} {v}" for i, v in enumerate(unpacked))
    compare(extra, native[len(expected):], "C codec")
    compare(expected + extra, lean_events(data), "Lean")
    return {
        "cases": len(cases), "input_sha256": hashlib.sha256(data.encode()).hexdigest(),
        "events": len(expected), "codec_events_c_python_lean": len(extra),
        "events_sha256": hashlib.sha256(("\n".join(native)+"\n").encode()).hexdigest(),
        "counts": {tag: sum(line.startswith(tag+" ") for line in expected)
                   for tag in "FfIiSMmDR"},
        "c_barrett_interval_endpoints": 2 * ((1 << 32) // Q + 1),
        "c_modular_pairs_per_operation": Q * Q,
        "c_pack11_roundtrips": 2048, "c_pack12_pairs": Q * Q, "c_packed12_validation_values": 4096,
    }
