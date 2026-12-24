"""Check the fixed sponge in the public replay.

The Lean input contains only public preimages and (domain, output length).
Python hashlib and the C sponge extracted from _pke_native.c are independent
checks. Neither one supplies digest bytes to the Lean KEM.
"""
from hashlib import sha256, sha3_256, shake_256
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
C = ROOT / "src/vcb_kem/_pke_native.c"
LEAN = ROOT / "formal/V5Keccak.lean"
SHAKE_TAGS = (b"VCB-KEM-1024/v0.4/X", b"VCB-KEM-1024/v0.5/J", b"VCB-KEM-1024/v0.5/KDF")
HASH_TAGS = (b"VCB-KEM-1024/v0.4/Hrho", b"VCB-KEM-1024/v0.4/Hsigma",
             b"VCB-KEM-1024/v0.4/G", b"VCB-KEM-1024/v0.5/Hek")


def digest(data):
    return sha256(data).hexdigest()


def require(ok, label):
    if not ok:
        raise ValueError("fixed sponge: " + label)


def kernel(text):
    def part(start, stop):
        a = text.index(start)
        return text[a:text.index(stop, a)]
    return ("#include <stdint.h>\n#include <stdio.h>\n#include <string.h>\n"
            + part("#define SHA3_RATE", "#define BCH_N")
            + part("typedef struct {\n    uint64_t state[25];", "static const uint16_t zetas")
            + part("static void secure_zero(", "VCB_NOOPTIMIZE")
            + part("static uint64_t rotate_left(", "static void derive_kdf("))


def tables(c, lean):
    def numbers(text, start, end, pat):
        section = text.split(start, 1)[1].split(end, 1)[0]
        return [int(x, 0) for x in re.findall(pat, section)]
    rc = numbers(c, "keccak_round_constants[24] = {", "};", r"0x[\da-fA-F]+")
    rot = numbers(c, "keccak_rotations[24] = {", "};", r"(\d+)u")
    dest = numbers(c, "keccak_permutation[24] = {", "};", r"(\d+)u")
    offsets = numbers(lean, "def offsets : Array ℕ := #[", "]", r"\d+")
    constants = numbers(lean, "def constants : List Lane := [", "]", r"0x[\da-fA-F]+")
    require(c.count("#define SHA3_RATE 136u\n") == 1, "rate")
    require(len(rc) == 24 and rc == constants, "round constants")
    require(len(offsets) == 25 and offsets[0] == 0 and len(rot) == 24
            and sorted(dest) == list(range(1, 25)), "lane inventory")
    current = 1
    for shift, nxt in zip(rot, dest, strict=True):
        y, x = divmod(current, 5)
        require(nxt == 5*((2*x + 3*y) % 5) + y and 0 < shift < 64
                and shift == offsets[current], "rotation or destination")
        current = nxt
    require(current == 1, "lane cycle")


DRIVER = r"""
int main(void) {
    unsigned n, d, len, x;
    static uint8_t data[131072], out[3072];
    Sponge s;
    while (scanf("%u %u %u", &d, &len, &n) == 3) {
        if (n > sizeof(data) || len > sizeof(out)) return 2;
        for (unsigned i=0; i<n; ++i) {
            if (scanf("%u", &x) != 1 || x>255) return 3;
            data[i] = (uint8_t)x;
        }
        sponge_init(&s);
        for (unsigned i=0; i<n; ) {
            unsigned take = n-i < 71 ? n-i : 71;
            sponge_update(&s, data+i, take);
            i += take;
        }
        if (d == 6 && len == 32) sha3_256(&s, out);
        else if (d == 31) {
            sponge_final(&s, 0x1fu);
            for (unsigned i=0; i<len; i+=3)
                shake_read(&s, out+i, len-i < 3 ? len-i : 3);
        } else return 4;
        for (unsigned i=0; i<len; ++i) printf("%02x", (unsigned)out[i]);
        putchar('\n');
    }
    return 0;
}
"""


def frames(payload):
    lines = payload.splitlines()
    require(len(lines) > 3 and len(lines) % 2 == 1, "incomplete frame list")
    known = set()
    for a, b in zip(lines[3::2], lines[4::2], strict=True):
        key = bytes(map(int, a.split()))
        require(key not in known, "duplicate preimage")
        known.add(key)
        result = bytes(map(int, b.split()))
        if key.startswith(SHAKE_TAGS):
            d = 31
        else:
            require(key.startswith(HASH_TAGS), "unrecognized domain")
            d = 6
        yield key, d, result


def edges():
    for n in (0, 1, 55, 134, 135, 136, 137, 270, 271, 272, 273):
        frame = bytes((7 + 31*i) % 256 for i in range(n))
        yield frame, 6, sha3_256(frame).digest()
        for size in (135, 136, 137, 273):
            yield frame, 31, shake_256(frame).digest(size)


def prepare(payload, *, native=False):
    c = C.read_text(encoding="utf8")
    tables(c, LEAN.read_text(encoding="utf8"))
    code = kernel(c)
    lines = payload.splitlines()[:3]
    cases = list(frames(payload))
    extra = list(edges())
    raw = bytearray()
    cdata = []
    for key, d, result in cases + extra:
        expected = sha3_256(key).digest() if d == 6 else shake_256(key).digest(len(result))
        require(expected == result, "hashlib output")
        frame = b" ".join(map(lambda x: str(x).encode(), key))
        lines.extend((frame, f"{d} {len(result)}".encode()))
        raw.extend(result)
        if native:
            cdata.append(f"{d} {len(result)} {len(key)} " + frame.decode())
    if native:
        from analysis.pke_trace import compiled_events
        out = compiled_events(code + DRIVER, "\n".join(cdata) + "\n")
        require(out == [v.hex() for _, _, v in cases + extra], "C sponge output")
    lean_input = b"\n".join(lines) + b"\n"
    return lean_input, bytes(raw), {
        "algorithm": "SHA3-256 + SHAKE256", "lean_input_sha256": digest(lean_input),
        "kernel_sha256": digest(code.encode()), "output_sha256": digest(raw),
        "game_frames": len(cases), "boundary_frames": len(extra), "output_bytes": len(raw),
        "scope": "Public frames only. No digest bytes supplied to Lean. No security-distance claim.",
    }
