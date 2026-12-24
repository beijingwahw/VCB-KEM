"""Compare public BCH execution traces from both C decoders, Python and Lean."""
from __future__ import annotations

import ast
from collections import Counter
import hashlib
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__" and not __package__:
    sys.path[:0] = [str(ROOT), str(ROOT / "src")]

from analysis import pke_trace
from scripts.verify_qrom import BCH_THEOREMS
from vcb_kem import bch

PKG = ROOT / "src/vcb_kem"
LEAN = ROOT / "formal/BCH.lean"
SOURCES = ("_bch_native.c", "_pke_native.c")


def cases():
    # Use deterministic public words, including two distinct non-codewords.
    msg = bytes((17*i + 3) % 256 for i in range(16))
    code = bch._encode_block_reference(msg)
    def flip(count):
        word = code.copy()
        for i in range(count):
            word[(37*i+11) % 252] ^= 1
        return word
    return [code, flip(1), flip(16), flip(17), [1] * 252]


def instrument(text):
    def through(first, last):
        if text.count(first) != 1:
            raise ValueError(f"missing or ambiguous BCH region {first}")
        a = text.index(first)
        return text[a:text.index(last, a) + len(last)]

    code = "\n".join((
        "#include <stdint.h>\n#include <stdio.h>\n#include <string.h>\n"
        "#define VCB_NOINLINE\n#define VCB_NOOPTIMIZE\n#define VCB_OPTIMIZE\n",
        through("#define BCH_N ", "#define BCH_GENERATOR_SIZE 125u"),
        through("static uint8_t gf_exp[510];", "\nVCB_OPTIMIZE\n"),
        through("static uint32_t ct_nonzero(", "    secure_zero(encoded, sizeof(encoded));\n}"),
    ))
    # All variable names and insertion sites refer to the arithmetic in the
    # source. Reject absent or ambiguous sites rather than skipping observations.
    hooks = (
        ("values[power - 1u] = (uint8_t)sum;", r'printf("S %u %u\n",power,sum);'),
        ("discrepancy, degree_mask\n            );", r'printf("D %u %u %u\n",step,index,discrepancy);'),
        ("updates[destination], destination_mask\n                );\n            }",
         r'printf("T %u %u %u",step,index,product); dump(updates,33); putchar(10);'),
        ("shift = ct_select32(1u, shift + 1u, update_mask);",
         r'printf("L %u %u %u %u %u %u",step,discrepancy,(unsigned)scale,degree,shift,previous_discrepancy);'
         r' dump(locator,33); dump(previous_locator,33); putchar(10);'),
        ("value = gf_multiply((uint8_t)value, inverse_location) ^ coefficient;",
         r'printf("R %u %u %u\n",location,index,value);'),
        ("root_count += root_flags[location];",
         r'printf("H %u %u %u\n",location,(unsigned)root_flags[location],root_count);'),
        ("corrected[BCH_N - 1u - index], correction_mask\n        );",
         r'printf("C %u %u\n",index,(unsigned)corrected[254-index]);'),
        ("work[position + offset], mask\n            );\n        }",
         r'printf("E %u ",position); for(unsigned z=0;z<255;z++)putchar(48+work[z]); putchar(10);'),
        ("difference |= encoded[index] ^ corrected[index];", r'printf("F %u %u\n",index,difference);'),
        ("output[index] = ct_select8((uint8_t)packed, 0u, ct_mask(valid));",
         r'printf("O %u %u\n",index,(unsigned)output[index]);'),
        ("*valid_output = valid;", r'printf("V %u\n",valid);'),
    )
    for marker, callback in hooks:
        if code.count(marker) != 1:
            raise ValueError(f"missing or ambiguous BCH event site {marker}")
        code = code.replace(marker, marker + "\n" + callback)
    init = through("    for (power = 0; power < BCH_N; ++power) {",
                   "    module = PyModule_Create(&module_definition);")
    init = init.split("    module = ")[0]
    code = code.replace("static uint32_t ct_nonzero(", """
static void dump(const uint8_t *arr, unsigned n) {
    for (unsigned i=0;i<n;i++) printf(" %u",(unsigned)arr[i]);
}
static uint32_t ct_nonzero(""")
    return code + r"""
int main(void) {
    uint32_t value=1, power, index, count;
""" + init + r"""
    for (unsigned a=0; a<256; a++) {
        printf("G %u",a);
        for (unsigned b=0; b<256; b++) printf(" %u",(unsigned)gf_multiply(a,b));
        putchar(10);
    }
    if (scanf("%u",&count)!=1) return 2;
    for (unsigned c=0; c<count; c++) {
        char text[253];
        uint8_t word[252],out[16];
        uint32_t ok;
        if (scanf("%252s",text)!=1 || strlen(text)!=252) return 3;
        for(unsigned i=0;i<252;i++) {
            if (text[i]!='0' && text[i]!='1') return 4;
            word[i]=(uint8_t)(text[i]-'0');
        }
        decode_validated(word,out,&ok);
    }
    return 0;
}
"""


# Append read-only observers to selected loops in a private AST copy. The
# original Python functions and the installed native extensions stay untouched.
OBSERVERS = {
    ("_calculate_syndromes", "power"): "emit('S',power,result[-1])",
    ("_error_locator", "step/index@discrepancy"): "emit('D',step,index,discrepancy)",
    ("_error_locator", "step/index@product"): "emit('T',step,index,product,*updates)",
    ("_error_locator", "step"): "emit('L',step,discrepancy,scale,degree,shift,"
                                "previous_discrepancy,*locator,*previous_locator)",
    ("_locator_roots", "location/index"): "emit('R',location,index,value)",
    ("_locator_roots", "location"): "emit('H',location,root_flags[location],root_count)",
    ("_decode_block_reference", "location"): "emit('C',location,corrected[254-location])",
    ("_encode_full", "position"): "emit('E',position,''.join(map(str,work)))",
    ("_decode_block_reference", "index"): "emit('F',index,difference)",
}


def observed_decoder(emit):
    tree = ast.parse((PKG / "bch.py").read_text(encoding="utf8"))
    pending = dict(OBSERVERS)

    def attach(fn, body, prefix=""):
        for node in body:
            if not isinstance(node, ast.For) or not isinstance(node.target, ast.Name):
                continue
            label = prefix + node.target.id
            attach(fn, node.body, label + "/")
            if fn == "_error_locator" and label == "step/index":
                assigned = {n.id for n in ast.walk(node) if isinstance(n, ast.Name)
                            and isinstance(n.ctx, ast.Store)}
                if "discrepancy" in assigned:
                    label += "@discrepancy"
                elif "product" in assigned:
                    label += "@product"
            observer = pending.pop((fn,label), None)
            if observer:
                node.body.extend(ast.parse(observer).body)

    names = {name for name, _ in OBSERVERS}
    tree.body = [fn for fn in tree.body if isinstance(fn, ast.FunctionDef) and fn.name in names]
    for fn in tree.body:
        attach(fn.name, fn.body)
    if pending or len(tree.body) != len(names):
        raise ValueError(f"unexpected Python BCH loops: {sorted(pending)}")
    env = {**vars(bch), "emit": emit}
    exec(compile(ast.fix_missing_locations(tree), "observed_bch.py", "exec"), env)
    return env["_decode_block_reference"]


def python_events(words):
    lines = []
    def emit(*args):
        lines.append(" ".join(map(str,args)))
    decode = observed_decoder(emit)
    for a in range(256):
        emit("G", a, *(bch._gf_multiply(a,b) for b in range(256)))
    accepted = []
    for w in words:
        result = decode(w)
        if result != bch._decode_block_reference(w) or result != bch.decode_block(w):
            raise ValueError("instrumented and original BCH decoders disagree")
        block, valid = result
        if not valid and any(block):
            raise ValueError("invalid result was not masked")
        accepted.append(valid)
        for i, value in enumerate(block):
            emit("O",i,value)
        emit("V",int(valid))
    return lines, accepted


def replay():
    words = cases()
    data = str(len(words)) + "\n" + "".join("".join(map(str,w)) + "\n" for w in words)
    expected, accepted = python_events(words)
    for source in SOURCES:
        code = instrument((PKG / source).read_text(encoding="utf8"))
        pke_trace.compare(expected, pke_trace.compiled_events(code, data), source)
    observed = pke_trace.lean_events(data, LEAN, BCH_THEOREMS)
    pke_trace.compare(expected, observed, "Lean BCH")
    return {
        "cases": len(words), "accepted": accepted, "gf_products": 256**2,
        "input_sha256": hashlib.sha256(data.encode()).hexdigest(),
        "events": len(expected), "counts": dict(Counter(row[0] for row in expected)),
        "events_sha256": hashlib.sha256(("\n".join(expected)+"\n").encode()).hexdigest(),
    }


if __name__ == "__main__":
    import json
    print(json.dumps(replay(), indent=2))
