"""Cross-check actual fixed SHAKE sampling in C and Python.

The C sampler is extracted from the pinned native source and compiled by the
same helper used by the replay suite. Python hashlib is an independent
reference. The checker records all 16 matrix positions for four public seeds,
including the first successful three-byte group and every accepted coefficient.
"""
from __future__ import annotations
import argparse, hashlib, json, struct
from pathlib import Path
from analysis import v5_dynamic_contract as dynamic, v5_sponge_contract as sponge
from analysis.pke_trace import compiled_events
from vcb_kem.randomness import sample_matrix

ROOT = Path(__file__).resolve().parents[1]
INPUT = ROOT / "analysis/real_sampler_inputs.txt"

def source_code():
    c = sponge.C.read_text(encoding="utf8")
    return (sponge.kernel(c)
        + c[c.index("static void xof_init("):c.index("static uint32_t ct_nonzero(")]
        + "\nenum { K=4,N=256,Q=3329 }; typedef uint16_t Matrix[K][K][N]; static unsigned reads[16];\n"
        + dynamic.extract(c).replace(
            "shake_read(&sponge, data, sizeof(data));",
            "reads[4*row+column]++; shake_read(&sponge, data, sizeof(data));")
        + '''\nint main(void){for(unsigned batch=0;batch<4;batch++){uint8_t seed[32];Matrix a;memset(a,255,sizeof(a));memset(reads,0,sizeof(reads));for(unsigned j=0;j<32;j++){unsigned x;if(scanf("%u",&x)!=1||x>255)return 4;seed[j]=(uint8_t)x;}sample_matrix(a,seed);for(unsigned i=0;i<16;i++){printf("%u",reads[i]);for(unsigned j=0;j<256;j++)printf(" %u",(unsigned)a[i/4][i%4][j]);putchar('\\n');}}return 0;}\n''')

def run(target: str):
    seeds = [bytes(map(int, line.split())) for line in INPUT.read_text().splitlines()]
    data = INPUT.read_text()
    lines = compiled_events(source_code(), data)
    if len(lines) != 64:
        raise ValueError(f"expected 64 rows, got {len(lines)}")
    raw = bytearray()
    counts = []
    for batch, seed in enumerate(seeds):
        matrix = sample_matrix(seed, 4, 4)
        for row in range(4):
            for col in range(4):
                values = list(map(int, lines[16 * batch + 4 * row + col].split()))
                count, coefficients = values[0], values[1:]
                if len(coefficients) != 256 or count <= 0:
                    raise ValueError("bad C sampler row")
                stream = hashlib.shake_256(
                    b"VCB-KEM-1024/v0.4/X\x01A" + seed + bytes((row, col))
                ).digest(768)
                accepted = []
                for offset in range(0, len(stream), 3):
                    word = int.from_bytes(stream[offset:offset + 3], "little")
                    accepted.extend(value for value in (word % 4096, word // 4096)
                                   if value < 3329)
                    if len(accepted) >= 256:
                        break
                if accepted[:256] != coefficients or offset // 3 + 1 != count:
                    raise ValueError("SHAKE stopping point mismatch")
                if coefficients != matrix[row][col]:
                    raise ValueError("C/Python coefficient mismatch")
                counts.append(count)
                raw.extend(struct.pack("<257H", *values))
    return {
        "schema": "vcb-real-fixed-shake-sampler-crosscheck-v1",
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "target": target,
        "seed_count": len(seeds),
        "matrix_positions": len(counts),
        "coefficients": len(counts) * 256,
        "record_bytes": len(raw),
        "count_min": min(counts),
        "count_max": max(counts),
        "count_sum": sum(counts),
        "input_sha256": hashlib.sha256(INPUT.read_bytes()).hexdigest(),
        "record_sha256": hashlib.sha256(raw).hexdigest(),
        "checks": ["native C output", "Python hashlib SHAKE256", "stopping group", "all coefficients"],
    }

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--target", required=True)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = run(args.target)
    print(json.dumps(result, indent=2, ensure_ascii=False))
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf8")

if __name__ == "__main__":
    main()
