"""Regression checks for the fixed permutation, all-seed proof and live replay."""
from __future__ import annotations

import json
from hashlib import sha3_256, shake_256
from pathlib import Path
import unittest

from analysis import v5_sponge_contract as sp, v5_round_lift as lift
from scripts import verify_qrom


def payload(rows):
    return b"1\n2\n3\n" + b"".join(
        (" ".join(map(str, b)) + "\n").encode() for row in rows for b in row
    )


class SpongeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.c = sp.C.read_text(encoding="utf8")
        cls.lean = sp.LEAN.read_text(encoding="utf8")

    def test_round_constants_offsets_and_cycle(self):
        sp.tables(self.c, self.lean)
        for before, after in (("keccak_rotations[24] = {\n    1u,", "keccak_rotations[24] = {\n    4u,"),
                              ("10u, 7u, 11u, 17u", "7u, 10u, 11u, 17u"),
                              ("0x0000000000008082", "0x0000000000008081"),
                              ("#define SHA3_RATE 136u", "#define SHA3_RATE 135u")):
            self.assertIn(before, self.c)
            with self.subTest(change=before), self.assertRaises(ValueError):
                sp.tables(self.c.replace(before, after), self.lean)
        for before, after in (("0,1,62,28", "0,1,62,27"), ("0x0000000000008082", "0x0000000000008072")):
            self.assertIn(before, self.lean)
            with self.subTest(change=before), self.assertRaises(ValueError):
                sp.tables(self.c, self.lean.replace(before, after))

    def test_symbolic_round_and_buffer_checks(self):
        self.assertEqual(len(lift.check(self.c, self.lean)), 64)
        for before, after in (("state[index + 15u] ^= temporary", "state[index + 10u] ^= temporary"),
                              ("temporary = current;", "temporary = state[destination];"),
                              ("sponge->squeezed++;", "sponge->squeezed += 2;"),
                              ("sponge->used] ^= domain", "sponge->used] ^= 0x06u"),
                              ("indices[0] = first_index", "indices[0] = second_index")):
            self.assertIn(before, self.c)
            with self.subTest(change=before), self.assertRaisesRegex(ValueError, "unsupported C body"):
                lift.check(self.c.replace(before, after), self.lean)
        with self.assertRaisesRegex(ValueError, "unsupported Lean round"):
            lift.check(self.c, self.lean.replace("let u := x + 3*y", "let u := x + 2*y"))

    def test_symbolic_paths_agree_without_samples(self):
        destinations, shifts = [], []
        offsets = [0] * 25
        lane = 1
        for i in range(24):
            y, x = divmod(lane, 5)
            offsets[lane] = (i+1)*(i+2)//2 % 64
            shifts.append(offsets[lane])
            lane = 5*((2*x+3*y) % 5)+y
            destinations.append(lane)
        self.assertEqual(lift.in_place(destinations, shifts), lift.functional(offsets))
        shifts[10] += 1
        self.assertNotEqual(lift.in_place(destinations, shifts), lift.functional(offsets))

    def test_lean_gets_no_expected_digests(self):
        a, b = sp.HASH_TAGS[0] + bytes(32), sp.SHAKE_TAGS[0] + bytes(36)
        v, w = sha3_256(a).digest(), shake_256(b).digest(768)
        data, raw, evidence = sp.prepare(payload([(a, v), (b, w)]))
        lines = data.splitlines()
        self.assertEqual(lines[:3], [b"1", b"2", b"3"])
        self.assertEqual(bytes(map(int, lines[3].split())), a)
        self.assertEqual(bytes(map(int, lines[5].split())), b)
        self.assertEqual(lines[4:7:2], [b"6 32", b"31 768"])
        self.assertEqual(raw[:800], v+w)
        self.assertEqual(evidence["game_frames"], 2)
        self.assertEqual(len(lines), 3 + 2 * (2 + len(list(sp.edges()))))
        self.assertTrue(all(len(row.split()) == 2 for row in lines[4::2]))

    def test_invalid_frame_lists_fail_closed(self):
        key = sp.HASH_TAGS[0] + bytes(32)
        v = sha3_256(key).digest()
        for msg, data in (("duplicate", payload([(key, v), (key, v)])),
                          ("unrecognized", payload([(b"OTHER", v)])),
                          ("hashlib", payload([(key, bytes(32))])),
                          ("incomplete", payload([(key, v)]) + b"0\n")):
            with self.subTest(error=msg), self.assertRaisesRegex(ValueError, msg):
                sp.prepare(data)

    def test_padding_and_squeeze_edges(self):
        rows = list(sp.edges())
        self.assertEqual(len(rows), 55)
        self.assertEqual({len(k) for k, _, _ in rows},
                         {0, 1, 55, 134, 135, 136, 137, 270, 271, 272, 273})
        for k, domain, value in rows:
            if domain == 6:
                self.assertEqual(value, sha3_256(k).digest())
            else:
                self.assertIn(len(value), (135, 136, 137, 273))
                self.assertEqual(value, shake_256(k).digest(273)[:len(value)])
        self.assertEqual(rows[0][2].hex(), "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a")
        self.assertEqual(rows[1][2][:16].hex(), "46b9dd2b0ba88d13233b3feb743eeb24")

    def test_alignment_at_arbitrary_periods(self):
        for p in (1, 2, 3, 5, 11, 64, 65, 4097, 2**1600):
            for n in (0, 1, 2, 127, 256, 100000):
                k = 136*p*(n+1) - 24
                self.assertGreaterEqual(k, n)
                for j in range(3):
                    block, pos = divmod(3*k + j, 136)
                    self.assertEqual((block+1) % p, 0)
                    self.assertEqual(pos, 64+j)

    def test_certificate_binds_fixed_game(self):
        def read(name):
            return json.loads(Path("analysis/results", name + ".json").read_bytes())

        lean = read("qrom-lean")
        outer = read("pure-public-v5-contract")
        core = read("pke-core-semantics")
        record = lean["v5_game_replay"]["fixed_sponge"]
        self.assertEqual(record["game_frames"], 883)
        self.assertEqual(record["boundary_frames"], 55)
        self.assertEqual(record["output_bytes"], 75267)
        self.assertEqual(outer["games"]["fixed_sponge"], record)
        self.assertEqual(core["fixed_sponge"], record)
        self.assertEqual(core["keccak_round"], lift.verify())
        self.assertEqual(outer["keccak_round"], core["keccak_round"])
        self.assertEqual(outer["security_obligations"]["fixed_instance"], "VCB.QGame.Joint.V5.fixed_bound")
        for path in ("V5Keccak.lean", "V5Sponge.lean", "V5Termination.lean",
                     "V5Fixed.lean", "V5Cursor.lean"):
            for name in verify_qrom.MODULES[path]:
                self.assertLessEqual(set(lean["checked_axioms"]["VCB."+name]), verify_qrom.STANDARD)
                self.assertIn(name, core["lean_theorems"])
        for tag in ("all_seeds", "matrix_chunks", "fixed_bound"):
            self.assertIn("VCB.QGame.Joint.V5." + tag, lean["checked_axioms"])


if __name__ == "__main__":
    unittest.main()
