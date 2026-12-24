import hashlib
from pathlib import Path
import unittest

from analysis import native_memory_diagnostic as diagnostic
from vcb_kem._native import load_native


class NativeMemoryBoundaryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.modules = {
            name: load_native(name) for name in ("_bch_native", "_pke_native")
        }
        cls.fixtures = diagnostic.FixtureFactory(20261101)

    def execute(self, case):
        arguments = tuple(
            diagnostic.decode_value(value, self.fixtures) for value in case.arguments
        )
        diagnostic.validate_expected(arguments, case.validation)
        function = getattr(self.modules[case.module], case.function)
        return diagnostic.invoke(function, arguments)

    def test_every_public_native_baseline_returns(self):
        for target in diagnostic.PUBLIC_TARGETS:
            case = next(
                case for case in diagnostic.build_corpus(seed=20261101, random_cases=0)
                if case.module == target.module and case.function == target.function
                and case.category == "baseline"
            )
            with self.subTest(module=case.module, function=case.function):
                outcome = self.execute(case)
                self.assertEqual(outcome["status"], "returned", outcome)

    def test_directed_type_length_arity_and_integer_extremes_stay_at_boundary(self):
        categories = {"type", "length", "arity", "integer-extreme"}
        cases = [
            case for case in diagnostic.build_corpus(seed=20261101, random_cases=0)
            if case.category in categories
        ]
        self.assertGreater(len(cases), 250)
        for case in cases:
            with self.subTest(case=case.case_id):
                outcome = self.execute(case)
                self.assertIn(outcome["status"], {"returned", "rejected"}, outcome)
                if outcome["status"] == "rejected":
                    self.assertIn(
                        outcome["exception"]["type"],
                        {"TypeError", "ValueError", "OverflowError"},
                    )

    def test_arbitrary_ciphertext_and_domain_valid_inputs_return(self):
        categories = {
            "arbitrary-ciphertext", "domain-valid-ek", "domain-valid-secret", "domain-valid-bch",
        }
        cases = [
            case for case in diagnostic.build_corpus(seed=20261101, random_cases=1)
            if any(case.category.startswith(category) for category in categories)
        ]
        self.assertEqual(len(cases), 14)
        for case in cases:
            with self.subTest(case=case.case_id):
                outcome = self.execute(case)
                self.assertEqual(outcome["status"], "returned", outcome)

    def test_report_binding_uses_verified_loaded_binary_bytes(self):
        bindings = diagnostic.native_bindings()
        for name, document in bindings.items():
            with self.subTest(module=name):
                loaded = document["loaded_binary"]
                self.assertEqual(loaded["source"], "verified-per-user-copy")
                path = Path(loaded["path"])
                self.assertEqual(path.resolve(), Path(self.modules[name].__file__).resolve())
                self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(), loaded["sha256"])
                self.assertEqual(loaded["sha256"], document["binary"]["sha256"])

    def test_real_child_process_executes_case_and_binds_binary(self):
        case = next(
            case for case in diagnostic.build_corpus(seed=20261101, random_cases=0)
            if case.module == "_bch_native" and case.function == "encode_block"
            and case.category == "baseline"
        )
        record = diagnostic.run_one(case, timeout=60)
        self.assertEqual(record["status"], "returned", record)
        self.assertEqual(record["outcome"]["result"]["length"], 252)
        self.assertEqual(
            record["binding"]["_bch_native"]["loaded_binary"]["sha256"],
            diagnostic.native_bindings("_bch_native")["_bch_native"]["loaded_binary"]["sha256"],
        )


if __name__ == "__main__":
    unittest.main()
