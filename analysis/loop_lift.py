"""Check the concrete twiddle table and translate the two GF loop idioms.

The translator only accepts the displayed straight-line loop templates. Its
output is checked against marked definitions in the two Lean modules.
"""
import ast
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
PKG = ROOT / "src/vcb_kem"
FORMAL = ROOT / "formal"

C_GF = """
static uint8_t gf_multiply(uint8_t left_operand, uint8_t right_operand)
{
    uint32_t left = left_operand;
    uint32_t right = right_operand;
    uint32_t result = 0;
    uint32_t round;
    for (round = 0; round < 8u; ++round) {
        result = ct_select32(result ^ left, result, ct_mask(right & 1u));
        right >>= 1;
        left <<= 1;
        left = ct_select32(left ^ 0x11du, left, ct_mask((left >> 8) & 1u));
    }
    return (uint8_t)(result & 0xffu);
}
"""
PY_GF = """
def _gf_multiply(left: int, right: int) -> int:
    result = 0
    for _ in range(8):
        result ^= left & -(right & 1)
        right >>= 1
        left <<= 1
        left ^= params.GF_POLYNOMIAL & -((left >> 8) & 1)
    return result & 0xFF
"""
BEGIN = "-- Begin loop extraction"
END = "-- End loop extraction"


def c_def(text, signature):
    marker = "static " + signature + "("
    if text.count(marker) != 1:
        raise ValueError(f"expected a unique {signature}")
    i = text.index(marker)
    return text[i:text.index("\n}", i) + 2]


def tokens(text):
    return re.findall(r"\w+|>>=|<<=|>>|<<|\+\+|\S", text)


def gf_block(copies, python, params):
    for c in copies:
        if tokens(c_def(c, "uint8_t gf_multiply")) != tokens(C_GF):
            raise ValueError("unsupported native GF round")
        if tokens(c_def(c, "uint32_t ct_mask")) != tokens(
                "static uint32_t ct_mask(uint32_t bit) {return 0u - bit;}"):
            raise ValueError("unexpected branch mask")
        selection = c_def(c, "uint32_t ct_select32")
        if tokens(selection) != tokens("""
                static uint32_t ct_select32(uint32_t left, uint32_t right, uint32_t mask) {
                  uint32_t result = (left & mask) | (right & ~mask);
                  secure_zero(&left, sizeof(left));
                  secure_zero(&right, sizeof(right));
                  secure_zero(&mask, sizeof(mask));
                  return result;
                }"""):
            raise ValueError("unsupported selector")
    fns = [n for n in ast.parse(python).body if isinstance(n, ast.FunctionDef)
           and n.name == "_gf_multiply"]
    if len(fns) != 1 or ast.dump(fns[0]) != ast.dump(ast.parse(PY_GF).body[0]):
        raise ValueError("unsupported Python GF round")
    polys = [ast.literal_eval(a.value) for a in ast.parse(params).body
             if isinstance(a, ast.Assign) and any(isinstance(t, ast.Name) and t.id == "GF_POLYNOMIAL"
                                                 for t in a.targets)]
    if polys != [0x11D]:
        raise ValueError("unexpected reduction polynomial")
    # The supported templates lower the accumulator, low-bit test, conditional
    # polynomial reduction, and unsigned shifts to explicit 32-bit registers.
    return BEGIN + """
def cRound (x y a : W) : W × W × W :=
  let r := select ((y &&& 1#32) == 1#32) (a ^^^ x) a
  let t := x <<< 1
  (select (((t >>> 8) &&& 1#32) == 1#32) (t ^^^ 285#32) t, y >>> 1, r)

def pyRound (x y a : W) : W × W × W :=
  let r := a ^^^ (x &&& (0#32 - (y &&& 1#32)))
  let t := x <<< 1
  (t ^^^ (285#32 &&& (0#32 - ((t >>> 8) &&& 1#32))), y >>> 1, r)
""" + END


def twiddles(c):
    tables = re.findall(r"static const uint16_t zetas\[128\] = \{([^{}]*)\};", c)
    if len(tables) != 1 or not re.fullmatch(r"\s*\d+u(?:\s*,\s*\d+u){127}\s*", tables[0]):
        raise ValueError("unsupported NTT twiddle table")
    entries = [int(v) for v in re.findall(r"(\d+)u", tables[0])]
    if any(v >= 3329 for v in entries):
        raise ValueError("noncanonical NTT twiddle")
    rows = [", ".join(map(str, entries[i:i+8])) for i in range(0, 128, 8)]
    return BEGIN + "\ndef sourceZetas : Array Nat := #[\n  " + ",\n  ".join(rows) + "]\n" + END


def check(text, expected):
    if text.count(BEGIN) != 1 or text.count(END) != 1 or expected not in text:
        raise ValueError("loop extraction differs from Lean source")


def blocks():
    pke, bch, py, params = [(PKG / f).read_text(encoding="utf8") for f in
                            ("_pke_native.c", "_bch_native.c", "bch.py", "params.py")]
    return {"BCH.lean": gf_block([pke, bch], py, params), "NTT.lean": twiddles(pke)}


def verify():
    for name, block in blocks().items():
        check((FORMAL / name).read_text(encoding="utf8"), block)
    return {"ntt_twiddles": 128, "gf_multiply_rounds": 8,
            "gf_sources": ["_pke_native.c", "_bch_native.c", "bch.py"]}


if __name__ == "__main__":
    for content in blocks().values():
        print(content)
