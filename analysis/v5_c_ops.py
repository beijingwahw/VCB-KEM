"""Recover the reviewed C round's writes and replay *every* written word.

The compiler runs the actual C loop, with a print after each word assignment.
A separate checker translates the same source into the typed V5CLanes tape.
Lean checks the tape for arbitrary input states. The source matcher, C compiler
and conversion to typed operations are not verified compilers.
"""
from __future__ import annotations

import re
import struct
from pathlib import Path
from analysis import v5_sponge_contract as sponge, v5_round_lift as lift
from analysis.v5_sponge_contract import require, digest

ROOT = Path(__file__).resolve().parents[1]
MODEL = ROOT / "formal/V5CLanes.lean"
MASK = (1 << 64) - 1
WIDTHS = {"parityTo": [5, 25, 25, 25, 25, 25], "xorLane": [25], "delta": [5, 5, 64],
          "loadT": [25], "loadC": [25], "writeRot": [25, 64], "advance": [],
          "copy": [5, 25], "mix": [25, 5, 5, 5], "constant": [25]}


def op(tag, *args):
    require(len(args) == len(WIDTHS[tag]) and
            all((1 if bound == 64 else 0) <= a < bound
                for a, bound in zip(args, WIDTHS[tag], strict=True)), "instruction operand")
    return (tag, *args)


def render(groups):
    def line(instr):
        tag, *args = instr
        text = ["." + tag]
        for value, bound in zip(args, WIDTHS[tag], strict=True):
            text.append(f"⟨{value},by decide⟩" if bound == 64 else str(value))
        return " ".join(text)
    return "\n\n".join(f"def {name}Ops : List Op := [\n  " + ",\n  ".join(map(line, group)) + "]"
                      for name, group in zip(("theta", "rho", "chi", "iota"), groups, strict=True))


def extract(c):
    """Unroll 5 + 5 + 24 + 5 iterations. Reject unknown control flow."""
    def table(name):
        values = re.findall(name + r"\[24\] = \{([^}]+)\};", c)
        require(len(values) == 1, "round table")
        parts = values[0].replace("\n", " ").split(",")
        require(len(parts) == 24 and all(re.fullmatch(r"[1-9]\d*u", a.strip()) for a in parts),
                "unsupported table entry")
        return [int(a.strip()[:-1]) for a in parts]

    def offsets(exprs, name):
        found = re.findall(r"state\[" + name + r"(?: \+ ([1-9]\d*)u)?\]", exprs)
        return [int(v or 0) for v in found]

    a = c.index("for (round = 0; round < 24u; ++round) {")
    body = " ".join(c[a:c.index("secure_zero(columns,", a)].split())
    parts = re.split(r"for \(index = 0; index < (\d+)u; \+\+index\) \{ ", body)
    require(len(parts) == 9 and parts[1::2] == ["5", "5", "24", "5"], "loop layout")
    # Match all expressions whose indices are lowered here. The control-flow
    # digest below also covers punctuation, casts, order, and the rotate helper.
    parity = offsets(parts[2], "index")
    target = offsets(parts[4], "index")
    change = re.findall(r"columns\[\(index \+ (\d+)u\) % 5u\]", parts[4])
    shift = re.search(r"rotate_left\(columns\[[^\]]+\], (\d+)u\)", parts[4])
    first = re.search(r"temporary = state\[(\d+)\];", parts[4])
    require(len(parity) == len(target) == 5 and len(change) == 2 and shift and first, "theta loop")
    theta = [op("parityTo", i, *(i+j for j in parity)) for i in range(5)]
    for i in range(5):
        theta.append(op("delta", *((i+int(j)) % 5 for j in change), int(shift[1])))
        theta.extend(op("xorLane", i+j) for j in target)
    rho = [op("loadT", int(first[1]))]
    for dst, rot in zip(table("keccak_permutation"), table("keccak_rotations"), strict=True):
        rho.extend((op("loadC", dst), op("writeRot", dst, rot), op("advance")))

    copies = re.findall(r"columns\[(\d+)\] = (state\[[^]]+\]);", parts[8])
    mixes = re.findall(r"(state\[row[^]]*\]) = columns\[(\d+)\] \^ \(\(~columns\[(\d+)\]\) & columns\[(\d+)\]\);", parts[8])
    end = re.search(r"state\[(\d+)\] \^= keccak_round_constants\[round\];", parts[8])
    require(len(copies) == len(mixes) == 5 and end, "row loop")
    chi = []
    for row in range(0, 25, 5):
        for dest, addr in copies:
            offset, = offsets(addr, "row")
            chi.append(op("copy", int(dest), row+offset))
        for addr, x, y, z in mixes:
            offset, = offsets(addr, "row")
            chi.append(op("mix", row+offset, int(x), int(y), int(z)))
    lift.check(c, sponge.LEAN.read_text(encoding="utf8"))
    return theta, rho, chi, [op("constant", int(end[1]))]


def verify(c, lean):
    groups = extract(c)
    tape = render(groups)
    require(lean.count(tape) == 1 and lean.count("def code := thetaOps ++ rhoOps ++ chiOps ++ iotaOps") == 1,
            "wrong Lean tape")
    return [instr for group in groups for instr in group], digest(tape.encode("utf8"))


def execute(ops, words, constants):
    def rot(x, n):
        return ((x << n) | (x >> (64-n))) & MASK

    state = list(words)
    columns = [None] * 5
    tmp = cur = None
    for rc in constants:
        for instr in ops:
            tag, *a = instr
            match tag:
                case "parityTo":
                    i, j, k, l, m, n = a
                    v = columns[i] = state[j] ^ state[k] ^ state[l] ^ state[m] ^ state[n]
                case "delta":
                    v = tmp = columns[a[0]] ^ rot(columns[a[1]], a[2])
                case "xorLane":
                    state[a[0]] ^= tmp
                    v = state[a[0]]
                case "loadT":
                    v = tmp = state[a[0]]
                case "loadC":
                    v = cur = state[a[0]]
                case "writeRot":
                    v = state[a[0]] = rot(tmp, a[1])
                case "advance":
                    v = tmp = cur
                case "copy":
                    v = columns[a[0]] = state[a[1]]
                case "mix":
                    i, j, k, l = a
                    v = state[i] = columns[j] ^ (~columns[k] & columns[l])
                case "constant":
                    state[a[0]] ^= rc
                    v = state[a[0]]
                case _:
                    raise ValueError("unknown lane operation")
            yield v


def instrument(source):
    # Capture only the just-written word. Never read uninitialized scratch.
    def insert(match):
        return match[0] + ' printf("%llu\\n", (unsigned long long)' + match[1] + ');'
    text = sponge.kernel(source)
    body, count = re.subn(r"(?m)^ +((?:columns|state)\[[^\]\n]+\]|temporary|current) (?:\^=|=) [^;]+;",
                          insert, text)
    require(count == 22, "instrumented assignment count")
    return body + r"""
int main(void) {
    uint64_t state[25];
    unsigned long long word;
    for (unsigned batch=0; batch<4; ++batch) {
        for (unsigned j=0; j<25; ++j) {
            if (scanf("%llu", &word)!=1) return 2;
            state[j]=(uint64_t)word;
        }
        keccak_permute(state);
    }
    return 0;
}
"""


RUNNER = """import V5CLanes
open VCB.Keccak VCB.Keccak.C
def written (r : Reg) : Op → Lane
  | .parityTo k _ _ _ _ _ | .copy k _ => r.columns k
  | .delta _ _ _ | .loadT _ | .advance => r.temporary
  | .loadC _ => r.current
  | .xorLane i | .writeRot i _ | .mix i _ _ _ | .constant i => r.state i

def traceWrites : IO Unit := do
  let rows ← IO.FS.lines "lanes.txt"
  let mut out := ByteArray.empty
  for row in rows do
    let input := ((row.splitOn " ").map (fun s => BitVec.ofNat 64 s.toNat!)).toArray
    unless input.size == 25 do throw (IO.userError "expected 25 lanes")
    let mut r : Reg := ⟨fun i => input[i.val]!,fun _ => 0,0,0⟩
    for rc in constants do
      for instr in code do
        r := exec rc r instr
        let v := (written r instr).toNat
        for i in [:8] do out := out.push (v >>> (8*i)).toUInt8
  IO.FS.writeBinFile "lanes.bin" out
#eval traceWrites
"""


def witness(*, native=False):
    source = sponge.C.read_text(encoding="utf8")
    ops, tape_hash = verify(source, MODEL.read_text(encoding="utf8"))
    table = source.split("keccak_round_constants[24] = {")[1].split("};")[0]
    constants = [int(x, 16) for x in re.findall(r"0x[\da-fA-F]+", table)]
    states = [[0]*25, [MASK]*25, [1 << ((17*i) % 64) for i in range(25)],
              [(0x0102030405060708 * (i+3)) & MASK for i in range(25)]]
    data = "".join(" ".join(map(str, words)) + "\n" for words in states)
    values = [value for words in states for value in execute(ops, words, constants)]
    require(len(values) == 4 * 24 * 159, "word count")
    raw = struct.pack(f"<{len(values)}Q", *values)
    if native:
        from analysis.pke_trace import compiled_events
        got = compiled_events(instrument(source), data)
        require([int(v) for v in got] == values, "C lane trace")
    return data, raw, {"states": len(states), "rounds": len(constants), "instructions": len(ops),
                       "written_words": len(values), "tape_sha256": tape_hash,
                       "output_sha256": digest(raw), "runner_sha256": digest(RUNNER.encode()),
                       "input_sha256": digest(data.encode()), "scope": "Pinned C round and typed Lean operations"}


def replay(directory, run, compiler):
    data, expected, evidence = witness(native=True)
    (directory / "lanes.txt").write_text(data, encoding="ascii", newline="\n")
    (directory / "RunLanes.lean").write_text(RUNNER, encoding="utf8", newline="\n")
    result = run(directory, compiler, "-DwarningAsError=true", "RunLanes.lean")
    require(not result and (directory / "lanes.bin").read_bytes() == expected, "Lean lane trace")
    return evidence
