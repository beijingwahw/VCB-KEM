"""Exact-image witnesses for the projected x86-64 programs in V5Kernels.

Offsets are for the recorded builds only. The input is a file read back from the
protected load path, never code executed by this reader. Re-layout needs review.
"""
from functools import lru_cache
from pathlib import Path
import re
import struct

from analysis.amd64_validation import HEADER, SEGMENT, sha

LEAN = Path(__file__).resolve().parents[1] / "formal/V5Kernels.lean"
# Compiler, module, RVA, instruction count, size. No scanning for byte substrings.
BLOCKS = {
    "gccNTT": ("gcc", "pke", 0x17a0, 30, 114),
    "clangNTT": ("clang", "pke", 0x1810, 24, 119),
    "msvcNTT": ("msvc", "pke", 0x65d1, 30, 116),
    "msvcReduce": ("msvc", "pke", 0x6d30, 11, 40),
    "gccSelect": ("gcc", "bch", 0x1288, 13, 34),
    "clangSelect": ("clang", "bch", 0x29e5, 10, 27),
    "msvcSelect": ("msvc", "bch", 0x1a60, 15, 49),
    "gccGF": ("gcc", "bch", 0x1630, 20, 61),
    "clangGF": ("clang", "bch", 0x1890, 18, 64),
    "msvcGF": ("msvc", "bch", 0x2b81, 20, 63),
}
SELECT_ENTRY = {"gcc": 0x1280, "clang": 0x29d0, "msvc": 0x1a60}


def require(ok, reason):
    if not ok:
        raise ValueError("native arithmetic witness mismatch: " + reason)


@lru_cache(maxsize=1)
def images(source):
    groups = re.findall(r"^def (\w+) : Program := \[\n(.+?)\n\n", source, re.M | re.S)
    require(len(groups) == len(BLOCKS) and {k for k, _ in groups} == set(BLOCKS), "programs")
    result = {}
    for key, body in groups:
        compiler, _, start, count, size = BLOCKS[key]
        lines = body.splitlines()
        require(len(lines) == count, key + " count")
        parts, calls = [], []
        pc = start
        for line in lines:
            match = re.fullmatch(r"  \(\[((?:0x[0-9a-f]{2},)*0x[0-9a-f]{2})\], fun s => .+", line)
            require(match, key + " instruction")
            ins = bytes.fromhex(match[1].replace("0x", "").replace(",", ""))
            require(1 <= len(ins) <= 15, key + " width")
            parts.append(ins)
            pc += len(ins)
            if ins[0] == 0xe8:
                require(len(ins) == 5, key + " call")
                calls.append(pc + int.from_bytes(ins[1:], "little", signed=True))
        require(pc == start + size, key + " extent")
        if key.endswith("GF"):
            require(calls == [SELECT_ENTRY[compiler]] * 2, key + " selector calls")
            require(parts[-1] == bytes((0x75, 256 - size)), key + " back edge")
        else:
            require(not calls, key + " unexpected call")
        result[key] = b"".join(parts)
    return result


def contract():
    source = LEAN.read_bytes()
    programs = images(source.decode().replace("\r\n", "\n"))
    return {
        "scope": "x86-64 live data, distinct butterfly cells, selector slots, normal ABI return",
        "full_native_equivalence": False,
        "lean_sha256": sha(source), "checker_sha256": sha(Path(__file__).read_bytes()),
        "theorems": ["VCB.Kernels." + name for name in
                     ("exact_image", "msvc_reduce", "round", "gf_prefix", "bch_product", "ntt_bytes")],
        "blocks": {name: {"compiler": cc, "module": mod, "rva": addr, "instructions": count,
                          "bytes": size, "code_sha256": sha(programs[name])}
                   for name, (cc, mod, addr, count, size) in BLOCKS.items()},
    }


def offset(raw, pe, addr, size):
    def region(pos, length):
        require(0 <= pos <= len(raw) and 0 <= length <= len(raw) - pos, "file extent")
        return raw[pos:pos + length]

    if pe:
        pos = int.from_bytes(region(60, 4), "little")
        signature, machine, count, width = struct.unpack("<4sHH12xH2x", region(pos, 24))
        require(raw[:2] == b"MZ" and signature == b"PE\0\0" and machine == 0x8664
                and width >= 2 and region(pos + 24, width)[:2] == b"\x0b\x02", "PE32+")
        sections = struct.iter_unpack("<8sIIII12xI", region(pos + 24 + width, count * 40))
        matches = [(name, base, span, file_size, file_pos, flags)
                   for name, span, base, file_size, file_pos, flags in sections
                   if base < addr + size and addr < base + max(span, file_size)]
        require(len(matches) == 1, "PE mapping")
        name, base, span, file_size, file_pos, flags = matches[0]
        require(name == b".text\0\0\0" and flags & 0xe0000020 == 0x60000020, "PE permissions")
    else:
        h = HEADER.unpack(region(0, HEADER.size))
        require(h[0][:7] == b"\x7fELF\x02\x01\x01" and h[1:4] == (3, 62, 1)
                and h[8:10] == (HEADER.size, SEGMENT.size), "ELF64")
        segments = SEGMENT.iter_unpack(region(h[5], SEGMENT.size * h[10]))
        matches = [s for s in segments if s[0] == 1 and s[3] < addr + size and addr < s[3] + s[6]]
        require(len(matches) == 1, "ELF mapping")
        _, flags, file_pos, base, _, file_size, span, _ = matches[0]
        require(flags & 7 == 5 and file_size <= span, "ELF permissions")
    require(base <= addr and addr + size <= base + min(span, file_size), "mapped extent")
    region(file_pos, file_size)
    return file_pos + addr - base


def expected(compiler, module, digest):
    blocks = {}
    for key, record in contract()["blocks"].items():
        if (record["compiler"], record["module"]) == (compiler, module):
            # Recorded PE .text is RVA 0x1000 at file offset 0x400.
            pos = record["rva"] - (0xc00 if compiler == "msvc" else 0)
            blocks[key] = dict(record, file_offset=pos)
    require(blocks, "unknown target")
    return {"binary_sha256": digest, "blocks": blocks}


def attest(raw, compiler, module, digest):
    require(sha(raw) == digest, "loaded file digest")
    report = expected(compiler, module, digest)
    for key, block in report["blocks"].items():
        size = block["bytes"]
        pos = offset(raw, compiler == "msvc", block["rva"], size)
        require(pos == block["file_offset"] and sha(raw[pos:pos + size]) == block["code_sha256"], key)
    return report
