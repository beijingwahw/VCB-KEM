"""Public v0.5 runtime replay, formal bindings and assumption checks."""

import ast
import csv
from fractions import Fraction
import io
import json
import unittest
from unittest.mock import patch

from analysis import implementation_contract as implementation
from analysis import v5_path_contract as contract, v5_paths, xof_contract
from analysis.mlwe_bound_certificate import certificate
from scripts.verify_qrom import MODULES, STANDARD


class V5PathTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = (contract.RESULTS / (v5_paths.BASE + ".csv")).read_bytes()
        cls.rows = list(csv.reader(io.StringIO(cls.raw.decode("ascii"))))

    def test_public_runtime_replay(self):
        result = contract.verify(replay=True)
        self.assertEqual(contract.encoded(result), contract.CONTRACT.read_bytes())
        self.assertEqual(result["calls"], 1536)
        self.assertEqual(set(result["runs"]), {"windows-msvc", "linux-gcc", "linux-clang"})
        for run in result["runs"].values():
            self.assertEqual(list(run["statistics"]), list(v5_paths.PATHS))
            self.assertEqual(set(run["mismatches"].values()), {0})

    def test_proof_and_implementation_bind_the_identical_witness(self):
        proof = json.loads((contract.RESULTS / "qrom-lean.json").read_bytes())
        path_digest = contract.checked_digest()
        self.assertEqual(proof["v5_path_contract_sha256"], path_digest)
        for name in ("V5Paths.lean", "V5Composition.lean"):
            self.assertEqual(proof["formal_sha256"][name],
                             contract.digest((contract.FORMAL.parent / name).read_bytes()))
            for theorem in MODULES[name]:
                deps = proof["checked_axioms"]["VCB." + theorem]
                self.assertLessEqual(set(deps), STANDARD)
                if name == "V5Paths.lean":
                    self.assertEqual(deps, [])
        wrapper = implementation.verify()
        self.assertEqual(wrapper["public_paths"]["sha256"], path_digest)
        self.assertEqual(wrapper["public_paths"]["native_selector_byte_cases"], 131072)
        self.assertFalse(wrapper["security_obligations"]["timing_used_in_security_bound"])

    def mutation(self, column, value):
        rows = [r[:] for r in self.rows]
        rows[2][column] = value
        stream = io.StringIO(newline="")
        csv.writer(stream, lineterminator="\n").writerows(rows)
        return stream.getvalue().encode("ascii")

    def test_rejects_wrong_order_duplicates_and_zero_duration(self):
        for index, value in ((0, "0"), (1, self.rows[1][1]), (3, "0"), (5, "-1"), (7, "3.5")):
            with self.subTest(index=index), self.assertRaises(ValueError):
                contract.read_rows(self.mutation(index, value))
        with self.assertRaises(ValueError):
            contract.read_rows(self.raw + self.raw)

    def test_checks_each_operation_result(self):
        for index in (4, 6, 8, 10):
            with self.subTest(index=index), self.assertRaisesRegex(ValueError, "mismatched keys"):
                contract.read_rows(self.mutation(index, "0" * 64))

    def test_digest_agreement_alone_is_insufficient(self):
        data = self.raw.replace(self.rows[1][2].encode(), b"0" * 64)
        with self.assertRaisesRegex(ValueError, "functional replay"):
            contract.read_rows(data, v5_paths.fixture())

    def test_rejects_swapped_selector_operands_in_source(self):
        src = implementation.PYTHON.read_text(encoding="utf-8")
        tree = ast.parse(src.replace("select_key(valid, reject, match)", "select_key(reject, valid, match)"))
        functions = {f.name: f for f in tree.body if isinstance(f, ast.FunctionDef)}
        with self.assertRaisesRegex(ValueError, "data flow"):
            implementation._path_statements(functions)


class V5AssumptionTests(unittest.TestCase):
    def test_mismatched_sample_scenarios_fail(self):
        def read(name):
            return json.loads((contract.RESULTS / name).read_bytes())
        mlwe = read("mlwe-bound-certificate.json")
        bridge = read("qrom-pure-public-v5-xof.json")
        base = read("qrom-pure-public-v5.json")
        with self.assertRaisesRegex(ValueError, "conditional MLWE"):
            implementation._check_scenarios(dict(mlwe, alpha4="0"), bridge, base)
        with self.assertRaisesRegex(ValueError, "conditional fixed-XOF"):
            implementation._check_scenarios(mlwe, dict(bridge, fixed_shake_advantage="0"), base)

    def test_no_unrequested_fixed_numeric_theorem(self):
        self.assertIsNone(certificate(Fraction(0), Fraction(0))["formal_theorem"])
        self.assertIsNone(xof_contract.verify()["ideal_bridge"]["epsilon_xof"])
        with self.assertRaises(ValueError):
            xof_contract.verify(Fraction(2))

    def test_rejects_wrong_xof_argument_order(self):
        src = xof_contract.V5.read_text(encoding="utf-8")
        tree = ast.parse(src.replace('b"/KDF" + message + ciphertext', 'b"/KDF" + ciphertext + message'))
        with self.assertRaisesRegex(ValueError, "framing"):
            xof_contract._check_return(xof_contract._function(tree, "_derive_key"),
                'hashlib.shake_256(VERSION_DOMAIN + b"/KDF" + message + ciphertext).digest(SHARED_KEY_BYTES)')

    def test_numeric_commands_require_explicit_values(self):
        from analysis import mlwe_bound_certificate, xof_bridge
        for mod in (mlwe_bound_certificate, xof_bridge):
            with (self.subTest(module=mod.__name__), patch("sys.argv", [mod.__name__]),
                  patch("sys.stderr", new=io.StringIO()), self.assertRaises(SystemExit) as ctx):
                mod.main()
            self.assertEqual(ctx.exception.code, 2)


if __name__ == "__main__":
    unittest.main()
