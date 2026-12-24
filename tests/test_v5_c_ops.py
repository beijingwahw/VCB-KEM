"""Guard the typed store tape, live C trace, and exact sampler stop."""
import json
from pathlib import Path
import unittest

from analysis import v5_c_ops as ops
from scripts import verify_qrom


class CLaneTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.c = ops.sponge.C.read_text(encoding="utf8")
        cls.model = ops.MODEL.read_text(encoding="utf8")
        cls.tape, cls.tape_hash = ops.verify(cls.c, cls.model)

    def test_recovered_phases_and_addresses(self):
        groups = ops.extract(self.c)
        self.assertEqual(list(map(len, groups)), [35, 73, 50, 1])
        self.assertEqual(groups[0][0], ("parityTo", 0, 0, 5, 10, 15, 20))
        self.assertEqual(groups[1][:4], [("loadT", 1), ("loadC", 10), ("writeRot", 10, 1), ("advance",)])
        self.assertEqual(groups[2][-1], ("mix", 24, 4, 0, 1))
        self.assertEqual(groups[3], [("constant", 0)])
        self.assertEqual(sorted(x[1] for x in groups[1] if x[0] == "writeRot"), list(range(1, 25)))
        self.assertEqual(len(self.tape), 159)
        self.assertEqual(self.model.count(ops.render(groups)), 1)

    def test_rejects_out_of_range_before_fin_conversion(self):
        for kind, values in (("loadT", [25]), ("writeRot", [5, 64]), ("writeRot", [5, 0]),
                             ("mix", [2, 0, 1, 5]), ("copy", [5, 0]), ("xorLane", [-1]),
                             ("advance", [1]), ("parityTo", [0, 1])):
            with self.subTest(kind=kind, args=values), self.assertRaisesRegex(ValueError, "operand"):
                ops.op(kind, *values)

    def test_rejects_changed_source(self):
        for old, new in (("10u, 7u, 11u, 17u", "25u, 7u, 11u, 17u"),
                         ("1u, 3u, 6u, 10u", "1u, 64u, 6u, 10u"),
                         ("temporary = state[1]", "temporary = state[2]"),
                         ("current = state[destination]", "current = temporary"),
                         ("columns[0] ^ ((~columns[1])", "columns[4] ^ ((~columns[1])"),
                         ("index < 24u; ++index", "index < 23u; ++index"),
                         ("state[index + 20u] ^= temporary", "state[index + 25u] ^= temporary")):
            self.assertIn(old, self.c)
            with self.subTest(edit=old), self.assertRaises(ValueError):
                ops.extract(self.c.replace(old, new))

    def test_rejects_changed_tape(self):
        for old, new in ((".xorLane 5,", ".xorLane 0,"),
                         (".advance,", ".loadC 10,"),
                         (".writeRot 10 ⟨1,by decide⟩", ".writeRot 10 ⟨2,by decide⟩"),
                         (".mix 24 4 0 1", ".mix 24 4 0 2"),
                         ("thetaOps ++ rhoOps", "rhoOps ++ thetaOps")):
            self.assertIn(old, self.model)
            with self.subTest(edit=old), self.assertRaisesRegex(ValueError, "Lean tape"):
                ops.verify(self.c, self.model.replace(old, new))

    def test_temporary_and_current_are_distinct(self):
        # Distinct values make an incorrect ordering of reads and writes visible.
        s = list(range(25))
        prefix = [("loadT", 1), ("loadC", 10), ("writeRot", 10, 1), ("advance",)]
        self.assertEqual(list(ops.execute(prefix, s, [0])), [1, 10, 2, 10])
        switched = [prefix[i] for i in (0, 2, 1, 3)]
        self.assertEqual(list(ops.execute(switched, s, [0])), [1, 2, 2, 2])

    def test_each_round_written_value_count(self):
        data, raw, record = ops.witness()
        self.assertEqual(len(data.splitlines()), 4)
        self.assertEqual(record["written_words"], 4*24*159)
        self.assertEqual(record["tape_sha256"], self.tape_hash)
        self.assertEqual(len(raw), 122112)
        self.assertEqual(raw[:158*8], bytes(158*8))
        self.assertEqual(int.from_bytes(raw[158*8:159*8], "little"), 1)
        self.assertEqual(record["output_sha256"],
                         "a0a1fc0a3b5e23f6f172ae69f324534bd18daf02859c392556e556c6db108680")

    def test_first_full_triple_and_refill_count(self):
        # Arrange the 256th accepted candidate at every triple boundary up to
        # 3072 bytes. The next candidate, when present, is also valid.
        for end in range(256, 2049):
            words = [0]*255 + [3329]*(end-256) + [3328, 1]
            values, used, size, steps, refills = [], 0, 768, 0, 0
            while len(values) < 256:
                steps += 1
                if 3*used + 3 > size:
                    size *= 2
                    refills += 1
                    continue
                for v in words[2*used:2*used+2]:
                    if v < 3329 and len(values) < 256:
                        values.append(v)
                used += 1
            self.assertEqual(values, [0]*255+[3328])
            self.assertEqual(used, (end+1)//2)
            self.assertEqual(steps, used+refills)
            self.assertLessEqual(3*used, size)
            if refills:
                self.assertGreater(3*used, size//2)

    def test_machine_proof_and_certificates(self):
        def read(name):
            return json.loads(Path("analysis/results", name + ".json").read_bytes())

        proof = read("qrom-lean")
        outer = read("pure-public-v5-contract")
        core = read("pke-core-semantics")
        self.assertEqual(outer["security_obligations"]["theorem"], "VCB.QGame.Joint.V5.Loop.loop_bound")
        uniform = outer["games"]["uniform_sampler"]
        self.assertEqual(uniform["theorem"], "VCB.QGame.Joint.V5.Loop.uniform_bound")
        self.assertEqual(uniform["period_theorem"], "VCB.QGame.Joint.V5.Loop.period_bound")
        self.assertEqual((uniform["block_size_round"], uniform["state_bits"]), (1607, 1600))
        self.assertEqual(core["uniform_sampler"], uniform)
        real = outer["games"]["real_sampler"]
        self.assertEqual(core["real_sampler"], real)
        self.assertTrue(real["all_targets_equal"])
        self.assertEqual(real["common_record_sha256"], "a3643b38b7cc98dc2e6c306e685f084089b6c72066c7b35cf3d81d01254e4202")
        self.assertTrue(all(set(v) <= verify_qrom.STANDARD for v in uniform["checked_axioms"].values()))
        trace = ops.witness()[2]
        self.assertEqual(proof["v5_game_replay"]["lane_trace"], trace)
        self.assertEqual(outer["games"]["lane_trace"], trace)
        self.assertEqual(core["lane_trace"], trace)
        modules = ("V5CLanes", "V5CBlock", "V5ScanLoop", "V5PythonLoop", "V5LoopGame")
        for mod in modules:
            for name in verify_qrom.MODULES[mod+".lean"]:
                self.assertLessEqual(set(proof["checked_axioms"]["VCB."+name]), verify_qrom.STANDARD)
                self.assertIn(name, core["lean_theorems"])
        for name in ("count_first", "loops_agree", "matrix_grow", "keys_eq", "programs_eq", "loop_bound", "concrete_functional_closure"):
            self.assertIn("VCB.QGame.Joint.V5.Loop."+name, proof["checked_axioms"])


if __name__ == "__main__":
    unittest.main()
