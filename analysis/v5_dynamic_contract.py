"""Replay the matrix loop with public byte streams requiring multiple refills.

Only the byte source and the wipe are stubbed in the extracted C kernel.
Python runs the actual function code with an isolated globals dictionary.
The typed Lean theorem covers arbitrary aligned prefixes of coherent streams.
"""
from __future__ import annotations

import hashlib
from pathlib import Path
import struct
from types import FunctionType

from vcb_kem import randomness

ROOT = Path(__file__).resolve().parents[1]
C_SOURCE = ROOT / "src/vcb_kem/_pke_native.c"
RUNNER = 'import V5End\n#eval VCB.QGame.Joint.V5.runMatrix "matrix.txt" "matrix.bin"\n'
# Number of initial rejections per lane. Include a last good word on
# either side of a pair, exactly at a refill boundary and just after it.
SKIP = (0, 1, 2, 3, 254, 255, 256, 257, 258, 511, 512, 767, 768, 769, 1024, 1792)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def streams():
    data, values, reads, requests = [], [], [], []
    for lane, skip in enumerate(SKIP):
        goods = [0, 3328, 1, 255, 256, 409, 2047, 2048]
        goods.extend((lane * 503 + i * 257) % 3329 for i in range(248))
        words = [3329 if j % 2 else 4095 for j in range(skip)] + goods
        # A final valid second candidate must be ignored if slot 255 is full.
        words.extend([1234] * (2048 - len(words)))
        data.append(b"".join((lo | hi << 12).to_bytes(3, "little")
                             for lo, hi in zip(words[::2], words[1::2], strict=True)))
        values.extend(goods)
        reads.append((skip + 257) // 2)
        sizes = [768]
        while sizes[-1] < 3 * reads[-1]:
            sizes.append(2 * sizes[-1])
        requests.append(sizes)
    return data, values, reads, requests


def check_python(data, values, requests):
    observed = [[] for _ in data]

    def source(seed, label, row, col):
        if (seed, label) != (bytes(32), b"A") or not 0 <= row < 4 or not 0 <= col < 4:
            raise ValueError("matrix domain")
        lane = 4 * row + col

        class Prefix:
            def digest(self, n):
                if n > len(data[lane]):
                    raise ValueError("matrix prefix exhausted")
                observed[lane].append(n)
                return data[lane][:n]

        return Prefix()

    fn = randomness.sample_matrix
    replay = FunctionType(fn.__code__, dict(fn.__globals__, _xof=source))
    actual = replay(bytes(32), 4, 4)
    if observed != requests or [x for row in actual for poly in row for x in poly] != values:
        raise ValueError("Python matrix values or refill order")


def extract(text):
    begin = text.index("static void sample_matrix(")
    end = text.index("static void matrix_ntt(", begin)
    return text[begin:end].strip()


PRELUDE = r"""
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
enum { K=4, N=256, Q=3329 };
typedef uint16_t Matrix[K][K][N];
typedef struct { unsigned lane; } Sponge;
static unsigned consumed[16];
static uint8_t data_source[16][3072];
static void xof_init(Sponge *s, const uint8_t *seed, const uint8_t *label,
                     uint8_t len, uint8_t i, uint8_t j) {
    if (len != 1 || *label != 'A' || i >= K || j >= K || seed[0]) exit(2);
    s->lane = 4*i+j;
}
static void shake_read(Sponge *s, uint8_t *out, size_t n) {
    unsigned i = s->lane;
    if (i >= 16 || n != 3 || consumed[i] >= 1024) exit(3);
    memcpy(out, data_source[i]+3*consumed[i]++, n);
}
static void secure_zero(void *dst, size_t n) { memset(dst,0,n); }
"""
DRIVER = r"""
int main(void) {
    Matrix mat;
    uint8_t seed[32] = {0};
    for (unsigned i=0; i<16; ++i) {
        for (unsigned j=0; j<3072; ++j) {
            unsigned v;
            if (scanf("%u", &v) != 1 || v > 255) return 4;
            data_source[i][j] = (uint8_t)v;
        }
    }
    sample_matrix(mat,seed);
    for (unsigned i=0; i<16; ++i) {
        printf("%u", consumed[i]);
        for (unsigned k=0; k<256; ++k)
            printf(" %u", (unsigned)mat[i/4][i%4][k]);
        printf("\n");
    }
    return 0;
}
"""


def witness(*, native=False):
    data, values, reads, requests = streams()
    check_python(data, values, requests)
    payload = "".join(" ".join(map(str, row)) + "\n" for row in data)
    kernel = extract(C_SOURCE.read_text(encoding="utf-8"))
    if native:
        from analysis.pke_trace import compiled_events
        rows = compiled_events(PRELUDE + kernel + DRIVER, payload)
        expected = [[count, *values[256*i:256*i+256]] for i, count in enumerate(reads)]
        if [list(map(int, line.split())) for line in rows] != expected:
            raise ValueError("C matrix values or consumption")
    output = struct.pack("<4096H", *values)
    summary = {"input_sha256": digest(payload.encode()), "output_sha256": digest(output),
               "c_kernel_sha256": digest(kernel.encode()), "runner_sha256": digest(RUNNER.encode()),
               "c_triples": reads, "python_prefix_bytes": requests, "coefficients": len(values),
               "scope": "Extracted matrix loop with a supplied byte source. No inference about SHAKE."}
    return payload, output, summary


def replay(directory, run, compiler):
    payload, expected, record = witness(native=True)
    (directory / "matrix.txt").write_bytes(payload.encode())
    (directory / "Matrix.lean").write_bytes(RUNNER.encode())
    output = run(directory, compiler, "-DwarningAsError=true", "Matrix.lean")
    if output or (directory / "matrix.bin").read_bytes() != expected:
        raise ValueError("Lean dynamic matrix replay")
    return record
