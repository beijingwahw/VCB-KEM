"""Match the complete validator in a specific x86-64 Linux ELF against the Lean image.

The ELF reader and the instruction semantics are trusted adapters.  No binary
is executed here.  The caller binds the file to the loaded module's digest.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import struct

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "formal/V5AMD64.lean"
SYMBOL = b"validate_packed12.constprop.0"
PREFIX = "VCB.QGame.Joint.V5.Loop.Binary.AMD64."
HEADER = struct.Struct("<16sHHIQQQIHHHHHH")
SECTION = struct.Struct("<IIQQQQIIQQ")
SYMENT = struct.Struct("<IBBHQQ")
SEGMENT = struct.Struct("<IIQQQQQQ")


def require(ok, detail):
    if not ok:
        raise ValueError(f"validator evidence mismatch: {detail}")


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def image():
    data = LEAN.read_text(encoding="utf8")
    matches = re.findall(r"^def image : List ℕ := \[([0-9a-fx, \n]+)\]$", data, re.M)
    require(len(matches) == 1, "Lean image declaration")
    raw = bytes(int(x.strip(), 16) for x in matches[0].split(","))
    require(len(raw) == 90, "Lean symbol size")
    return raw


def contract():
    code = image()
    return {
        "scope": "Validator only, Linux x86-64, GCC. Projected instruction semantics with read-only memory and normal RET.",
        "full_native_equivalence": False,
        "symbol": SYMBOL.decode(), "bytes": len(code), "code_sha256": sha(code),
        "lean_sha256": sha(LEAN.read_bytes()), "checker_sha256": sha(Path(__file__).read_bytes()),
        "loop_iterations": 43008, "table_bytes": 129024,
        "theorems": [PREFIX + name for name in (
            "decode_image", "one_step", "loop_all", "full_scan", "access_exact",
            "addresses", "region", "returned", "reader_equivalence")],
    }


def extract(raw):
    """Require an unambiguous local STT_FUNC in a file-backed executable segment."""
    def region(off, size):
        require(0 <= off <= len(raw) and 0 <= size <= len(raw) - off, "file extent")
        return raw[off:off + size]

    h = HEADER.unpack(region(0, HEADER.size))
    require(h[0][:7] == b"\x7fELF\x02\x01\x01" and h[1:4] == (3, 62, 1), "ELF64 x86-64")
    require(h[8] == HEADER.size and h[9] == SEGMENT.size and h[11] == SECTION.size,
            "ELF entry widths")
    sections = list(SECTION.iter_unpack(region(h[6], h[11] * h[12])))
    segments = list(SEGMENT.iter_unpack(region(h[5], h[9] * h[10])))
    found = []
    for sym in sections:
        if sym[1] != 2:
            continue
        require(sym[9] == SYMENT.size and sym[5] % SYMENT.size == 0 and sym[6] < len(sections),
                "symbol table")
        names = sections[sym[6]]
        require(names[1] == 3, "symbol names")
        strings = region(names[4], names[5])
        for name, info, _, idx, addr, size in SYMENT.iter_unpack(region(sym[4], sym[5])):
            if not strings.startswith(SYMBOL + b"\0", name):
                continue
            require(info == 2 and 0 < idx < len(sections), "local function")
            text = sections[idx]
            require(text[1] == 1 and text[2] & 7 == 6, "executable read-only section")
            require(size == 90 and 0 <= addr - text[3] <= text[5] - size, "function bounds")
            offset = text[4] + addr - text[3]
            covering = [p for p in segments if p[0] == 1 and p[3] <= addr < p[3] + p[6]]
            require(len(covering) == 1, "load segment")
            p = covering[0]
            require(p[1] & 7 == 5 and p[2] + addr - p[3] == offset and
                    addr + size <= p[3] + p[5] and p[5] <= p[6], "executable mapping")
            found.append((addr, offset, region(offset, size)))
    require(len(found) == 1, "unique validator")
    return found[0]


def attest(raw, expected_digest):
    address, offset, code = extract(raw)
    require(code == image(), "complete instruction stream")
    require(sha(raw) == expected_digest, "loaded ELF digest")
    return dict(contract(), elf_sha256=sha(raw), symbol_address=address, file_offset=offset)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    args = parser.parse_args()
    reports = ROOT / "analysis/results"
    expected = json.loads((reports / "side-channel-contract.json").read_bytes())
    digest = expected["runs"]["linux-gcc"]["pke"]["native_sha256"]["pke"]
    print(json.dumps(attest(args.elf.read_bytes(), digest), indent=2))


if __name__ == "__main__":
    main()
