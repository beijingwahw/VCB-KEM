"""Compare native and Python v0.5 key codecs on each platform.

The driver supplies every triple to the actual decoder and validity loop.
For the validator it isolates one pair among known zeroes. For the packer it
also checks canonical residues after reducing each 12-bit word separately.
"""

from __future__ import annotations

import hashlib
from pathlib import Path
import re

from analysis.pke_trace import compiled_events

ROOT = Path(__file__).resolve().parents[1]
C_SOURCE = ROOT / "src/vcb_kem/_pke_native.c"
MODEL = ROOT / "formal/V5Binary.lean"
PY_CODEC = ROOT / "src/vcb_kem/codec.py"
PY_PKE = ROOT / "src/vcb_kem/pke.py"
PARAMETERS = {"N": 256, "Q": 3329, "K": 4, "LAYERS": 84,
              "POLY_BYTES": 384, "POLY_VECTOR_BYTES": 129024, "EK_SIZE": 129056}
PAIRS = 1 << 24
CANONICAL = 3329 * 3329

DRIVER = r"""
static uint8_t table[POLY_VECTOR_BYTES];

int main(void)
{
    uint8_t packed[POLY_BYTES], roundtrip[POLY_BYTES];
    Poly decoded;
    uint32_t tested = 0, accepted = 0, invalid_slots = 0;
    const uint32_t pairs = N / 2u;
    for (uint32_t base = 0; base < 16777216u; base += pairs) {
        for (uint32_t i = 0; i < pairs; ++i) {
            uint32_t n = base + i;
            for (uint32_t j = 0; j < 3; ++j)
                packed[3*i+j] = (uint8_t)(n >> (8*j));
        }
        memset(decoded, 255, sizeof(decoded));
        unpack_poly12(decoded, packed);
        for (uint32_t i = 0; i < pairs; ++i) {
            uint32_t n = base + i, x = n % 4096u, y = n / 4096u;
            if (decoded[2*i] != x || decoded[2*i+1] != y)
                return 10;
            uint8_t *slot = table + 3*i;
            memcpy(slot, packed + 3*i, 3);
            int valid = (x < Q && y < Q);
            if (validate_packed12(table, 1) != valid)
                return 11;
            memset(slot, 0, 3);
            tested++;
            accepted += (uint32_t)valid;
            decoded[2*i] = (uint16_t)(x % Q);
            decoded[2*i+1] = (uint16_t)(y % Q);
        }
        memset(roundtrip, 255, sizeof(roundtrip));
        pack_poly12(roundtrip, decoded);
        for (uint32_t i = 0; i < pairs; ++i) {
            uint32_t n = base + i;
            uint32_t want = (n % 4096u) % Q + 4096u * ((n / 4096u) % Q);
            for (uint32_t j = 0; j < 3; ++j)
                if (roundtrip[3*i+j] != (uint8_t)(want >> (8*j)))
                    return 12;
        }
    }
    /* Check that the production loop reaches the last pair of every
       polynomial and preserves an earlier failure across later valid rows. */
    if (!validate_packed12(table, K * LAYERS))
        return 13;
    for (uint32_t poly = 0; poly < K * LAYERS; ++poly) {
        for (uint32_t side = 0; side < 2; ++side) {
            uint32_t n = Q << (12u * side);
            uint8_t *slot = table + (poly + 1u)*POLY_BYTES - 3u;
            for (uint32_t j = 0; j < 3; ++j)
                slot[j] = (uint8_t)(n >> (8*j));
            if (validate_packed12(table, K * LAYERS))
                return 14;
            memset(slot, 0, 3);
            invalid_slots++;
        }
    }
    printf("%u %u %u\n", (unsigned)tested, (unsigned)accepted, (unsigned)invalid_slots);
    return 0;
}
"""


def check_layout(text: str) -> None:
    """Check key offsets at the three core call sites before testing the primitives.

    These are restricted source templates, not a general C parser. For loops
    using a different layout the matcher must be updated before certifying it.
    """
    offset = "size_t offset = ((size_t)layer * K + row) * POLY_BYTES;"
    row = "for (row = 0; row < K; ++row) {"
    layer = "for (layer = 0; layer < LAYERS; ++layer) {"
    expected = {
        "generate_key_core": (
            f"{row} Poly public_poly; {offset} poly_add(public_poly, product[row], error[row]); "
            "pack_poly12(encapsulation_key + offset, public_poly); "
            "pack_poly12(secret_key + offset, secret[row]);",
            "memcpy(encapsulation_key + POLY_VECTOR_BYTES, rho, 32u);",
        ),
        "encrypt_core": (
            f"{row} {offset} unpack_poly12(public_vector[row], encapsulation_key + offset); }}",
            "sample_matrix(matrix, encapsulation_key + POLY_VECTOR_BYTES);",
        ),
        "decrypt_core": (
            f"{row} {offset} unpack_poly12(secret[row], secret_key + offset); }}",
        ),
    }
    for function, required in expected.items():
        matches = re.findall(rf"^static void {function}\([^{{]+\)\n\{{(.*?)^\}}", text, re.M | re.S)
        if len(matches) != 1:
            raise ValueError(f"key layout definition: {function}")
        body = " ".join(matches[0].split())
        if (body.count(layer) != 1 or body.count("pack_poly12(") != (2 if function == "generate_key_core" else 1)
                or any(body.count(chunk) != 1 for chunk in required)
                or body.index(layer) > body.index(required[0])):
            raise ValueError(f"key layout mismatch: {function}")


def extract(text: str) -> str:
    constants = []
    for name, size in PARAMETERS.items():
        if re.findall(rf"^#define\s+{name}\s+(\S+)\s*$", text, re.M) != [f"{size}u"]:
            raise ValueError(f"key codec parameter drift: {name}")
        constants.append(f"#define {name} {size}u")
    poly = "typedef uint16_t Poly[N];"
    if text.splitlines().count(poly) != 1:
        raise ValueError("polynomial type")
    bodies = []
    for name in ("pack_poly12", "unpack_poly12", "validate_packed12"):
        matches = re.findall(rf"^static (?:int|void) {name}\([^{{]+\)\n\{{.*?^\}}",
                             text, re.M | re.S)
        if len(matches) != 1 or "#" in matches[0]:
            raise ValueError(f"unsupported codec definition: {name}")
        bodies.append(matches[0])
    check_layout(text)
    # In particular invalid must accumulate across pairs. A test of one
    # isolated bad pair would not rule out an XOR in place of the OR.
    validator = " ".join(bodies[-1].split())
    if not validator.endswith(
        "{ uint32_t invalid = 0; uint32_t index; uint32_t count = polynomial_count * (N / 2u); "
        "for (index = 0; index < count; ++index) { const uint8_t *packed = input + (size_t)index * 3u; "
        "uint32_t first = (uint32_t)packed[0] | ((uint32_t)(packed[1] & 0x0fu) << 8); "
        "uint32_t second = (uint32_t)(packed[1] >> 4) | ((uint32_t)packed[2] << 4); "
        "invalid |= (uint32_t)(first >= Q) | (uint32_t)(second >= Q); } return invalid == 0u; }"
    ):
        raise ValueError("key validation loop mismatch")
    for function, parameter, core in (("encrypt", "encapsulation_key", "encrypt_core"),
                                      ("decrypt", "secret", "decrypt_core")):
        matches = re.findall(rf"^static PyObject \*native_{function}\([^{{]+\)\n\{{(.*?)^\}}",
                             text, re.M | re.S)
        guard = rf"if \(!validate_packed12\({parameter}, K \* LAYERS\)\) \{{[^{{}}]*return NULL;\s*\}}"
        if len(matches) != 1 or matches[0].count(core + "(") != 1:
            raise ValueError(f"unsupported entry point: {function}")
        before = matches[0].split(core + "(")[0]
        if len(re.findall(guard, before)) != 1 or matches[0].count("validate_packed12") != 1:
            raise ValueError(f"missing key validation before {core}")
    return "\n".join(["#include <stdint.h>", "#include <stdio.h>", "#include <string.h>",
                      *constants, poly, *bodies, DRIVER])


def contract() -> dict:
    code = extract(C_SOURCE.read_text(encoding="utf8"))
    return {
        "schema": "vcb-v5-key-codec-v1",
        "driver_sha256": hashlib.sha256(code.encode()).hexdigest(),
        "matcher_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "model_sha256": hashlib.sha256(MODEL.read_bytes()).hexdigest(),
        "python_sha256": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in (PY_CODEC, PY_PKE)},
        "python_triples": PAIRS,
        "distinct_vector_pairs": PARAMETERS["POLY_VECTOR_BYTES"] // 3,
        "triples": PAIRS, "canonical": CANONICAL, "noncanonical": PAIRS - CANONICAL,
        "full_vector_invalid_slots": 84 * 4 * 2,
        "scope": "All triples in batches through Python and native codecs, isolated native validity checks. "
                 "Distinct Python pair indices and native rejection at each polynomial end. "
                 "Compiler, source matcher and runtime trusted.",
    }


def check_python() -> None:
    """Compare against little-endian integers, independently of the C driver."""
    from vcb_kem import codec, pke
    low = list(range(4096))
    for high in range(4096):
        raw = b"".join((x + 4096 * high).to_bytes(3, "little") for x in low)
        got = codec.unpack_coefficients(raw, 12, 8192)
        if got[::2] != low or got[1::2] != [high] * len(low):
            raise ValueError(f"Python 12-bit decoding mismatch at high={high}")
        if codec.pack_coefficients(got, 12) != raw:
            raise ValueError(f"Python 12-bit packing mismatch at high={high}")
    # Position tags are canonical, unique, and independent of the nested
    # source indexing. Verify each coordinate before re-serializing.
    size = PARAMETERS["POLY_VECTOR_BYTES"] // 3
    data = b"".join((i % 3329 + 4096 * (i // 3329)).to_bytes(3, "little") for i in range(size))
    table = pke._unpack_vector(data)
    if len(table) != 84 or any(len(rows) != 4 for rows in table):
        raise ValueError("Python 12-bit vector dimensions")
    for layer, rows in enumerate(table):
        for row, poly in enumerate(rows):
            base = 128 * (4 * layer + row)
            if len(poly) != 256 or any((poly[2*i], poly[2*i+1]) != ((base+i) % 3329, (base+i) // 3329)
                                       for i in range(128)):
                raise ValueError("Python 12-bit vector order")
    if pke._pack_vector(table) != data:
        raise ValueError("Python 12-bit vector packing")


def verify_compiled() -> dict:
    record = contract()
    code = extract(C_SOURCE.read_text(encoding="utf8"))
    lines = compiled_events(code, "")
    if lines != [f"{PAIRS} {CANONICAL} {record['full_vector_invalid_slots']}"]:
        raise ValueError("compiled key codec mismatch")
    check_python()
    if record != contract():
        raise ValueError("key codec changed during verification")
    return record
