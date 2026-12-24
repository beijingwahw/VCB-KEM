import hashlib
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from contextlib import redirect_stdout
from unittest.mock import patch

from analysis import native_memory_diagnostic as diagnostic


class NativeMemoryCorpusTests(unittest.TestCase):
    def test_corpus_is_seeded_bounded_and_covers_every_public_entry(self):
        first = diagnostic.build_corpus(seed=12345, random_cases=2)
        second = diagnostic.build_corpus(seed=12345, random_cases=2)
        self.assertEqual([case.document() for case in first], [case.document() for case in second])
        self.assertEqual(diagnostic.corpus_sha256(first), diagnostic.corpus_sha256(second))
        self.assertNotEqual(
            diagnostic.corpus_sha256(first),
            diagnostic.corpus_sha256(diagnostic.build_corpus(seed=12346, random_cases=2)),
        )
        self.assertLessEqual(len(first), diagnostic.MAX_CASES)
        self.assertEqual({(case.module, case.function) for case in first}, set(diagnostic.TARGET_BY_NAME))
        for target in diagnostic.PUBLIC_TARGETS:
            categories = {
                case.category for case in first
                if (case.module, case.function) == (target.module, target.function)
            }
            with self.subTest(target=target.function, categories=categories):
                self.assertLessEqual({"baseline", "arity", "type", "length"}, categories)
        for name in ("select", "finish"):
            categories = {case.category for case in first if case.function == name}
            self.assertIn("integer-extreme", categories)
        self.assertIn("domain-valid-ek", {case.category for case in first})
        self.assertIn("domain-valid-secret", {case.category for case in first})
        self.assertIn("domain-valid-bch", {case.category for case in first})
        self.assertIn("arbitrary-ciphertext", {case.category for case in first})
        for invalid in (-1, diagnostic.MAX_RANDOM_CASES + 1, 1.5):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                diagnostic.build_corpus(random_cases=invalid)

    def test_every_expected_domain_is_independently_checked(self):
        fixtures = {
            "valid_ek": bytes(129056),
            "valid_secret": bytes(129024),
            "valid_ciphertext": bytes(1576),
            "valid_bch_short": bytes(252),
            "valid_bch_full": bytes(255),
            "domain_ek": diagnostic._domain_packed(12345, "domain-ek", include_rho=True),
            "domain_secret": diagnostic._domain_packed(12345, "domain-secret"),
            "arbitrary_ciphertext": diagnostic._shake(12345, "arbitrary_ciphertext", 1576),
            "arbitrary_bch_short": bytes(252),
            "arbitrary_bch_full": bytes(255),
        }
        checked = set()
        for case in diagnostic.build_corpus(seed=12345, random_cases=2):
            if case.validation is None:
                continue
            arguments = tuple(diagnostic.decode_value(value, fixtures) for value in case.arguments)
            with self.subTest(case=case.case_id):
                diagnostic.validate_expected(arguments, case.validation)
            checked.add(case.validation["rule"])
            if case.validation["rule"] == "bits":
                value = arguments[case.validation["argument"]]
                self.assertTrue(set(value) <= {0, 1})
            if case.category.startswith("arbitrary-ciphertext"):
                self.assertEqual(len(arguments[1]), 1576)
        self.assertEqual(checked, {"packed12", "bits", "length"})
        invalid = bytearray(fixtures["domain_secret"])
        invalid[1] |= 0x0F
        with self.assertRaises(ValueError):
            diagnostic._validate_packed12(bytes(invalid), 129024, 0)

    def test_serialization_preserves_native_boundary_types_and_bounds(self):
        fixtures = {"valid_bch_short": b"abc"}
        value = {"kind": "resize", "length": 5, "value": diagnostic._fixture("valid_bch_short")}
        self.assertEqual(diagnostic.decode_value(value, fixtures), b"abc\xA5\xA5")
        converted = diagnostic._convert(diagnostic._fixture("valid_bch_short"), "bytearray")
        self.assertEqual(diagnostic.decode_value(converted, fixtures), bytearray(b"abc"))
        viewed = diagnostic._convert(diagnostic._fixture("valid_bch_short"), "memoryview")
        self.assertIsInstance(diagnostic.decode_value(viewed, fixtures), memoryview)
        for value in diagnostic.INTEGER_EXTREMES:
            self.assertEqual(diagnostic.decode_value(diagnostic._integer(value), {}), value)
        with self.assertRaises(ValueError):
            diagnostic.decode_value({"kind": "resize", "length": 300001, "value": diagnostic._bytes(b"x")}, {})
        with self.assertRaises(ValueError):
            diagnostic.decode_value({"kind": "int", "value": str(1 << 5000)}, {})

    def test_case_round_trip_rejects_unknown_or_noncanonical_documents(self):
        case = diagnostic.build_corpus(seed=7, random_cases=0)[0]
        self.assertEqual(diagnostic.case_from_document(case.document()), case)
        with self.assertRaises(ValueError):
            diagnostic.case_from_document(case.document() | {"unexpected": True})
        with self.assertRaises(ValueError):
            diagnostic.case_from_document(case.document() | {"function": "unknown"})


class NativeMemoryWorkerTests(unittest.TestCase):
    def case(self):
        return diagnostic.build_corpus(seed=99, random_cases=0)[0]

    def test_invoke_distinguishes_returns_rejections_and_unexpected_exceptions(self):
        returned = diagnostic.invoke(lambda value: value, (b"abc",))
        self.assertEqual(returned["status"], "returned")
        self.assertEqual(returned["result"]["sha256"], hashlib.sha256(b"abc").hexdigest())

        def reject(exception):
            raise exception

        for exception in (TypeError("type"), ValueError("value"), OverflowError("overflow")):
            with self.subTest(exception=type(exception).__name__):
                self.assertEqual(diagnostic.invoke(reject, (exception,))["status"], "rejected")
        self.assertEqual(diagnostic.invoke(reject, (RuntimeError("bug"),))["status"], "unexpected-exception")

    def test_posix_signal_is_contained_and_saved_with_exact_case(self):
        case = self.case()
        ready = json.dumps({"event": "ready", "case_id": case.case_id, "binding": {}}) + "\n"
        invoking = json.dumps({"event": "invoking", "case_id": case.case_id}) + "\n"
        completed = subprocess.CompletedProcess(["worker"], -11, ready + invoking, "")
        with tempfile.TemporaryDirectory() as directory:
            with (
                patch.object(diagnostic, "_launch", return_value=completed),
                patch.object(diagnostic.os, "name", "posix"),
            ):
                record = diagnostic.run_one(case)
            self.assertEqual(record["status"], "crash-signal")
            self.assertEqual(record["signal_number"], 11)
            self.assertEqual(record["binding"], {})
            corpus_hash = diagnostic.corpus_sha256([case])
            path = diagnostic.save_crash_case(Path(directory), corpus_hash, "ab" * 32, record)
            saved = json.loads(path.read_text(encoding="utf-8"))
            self.assertEqual(saved["schema"], diagnostic.CRASH_SCHEMA)
            self.assertEqual(saved["record"]["case"], case.document())
            self.assertEqual(diagnostic.case_from_document(saved["record"]["case"]), case)
            self.assertEqual(saved["corpus_sha256"], corpus_hash)
            with self.assertRaises(FileExistsError):
                diagnostic.save_crash_case(Path(directory), corpus_hash, "ab" * 32, record)

    def test_timeout_and_pre_ready_failures_are_not_called_native_crashes(self):
        case = self.case()
        expired = subprocess.TimeoutExpired(["worker"], 1, output=b"partial", stderr=b"timeout")
        with patch.object(diagnostic, "_launch", side_effect=expired):
            self.assertEqual(diagnostic.run_one(case)["status"], "timeout")
        failed = subprocess.CompletedProcess(["worker"], 2, "", "import failed")
        with patch.object(diagnostic, "_launch", return_value=failed):
            record = diagnostic.run_one(case)
        self.assertEqual(record["status"], "harness-error")
        self.assertFalse(record["worker_ready"])
        ready = json.dumps({"event": "ready", "case_id": case.case_id, "binding": {}}) + "\n"
        setup_failure = subprocess.CompletedProcess(["worker"], -11, ready, "")
        with patch.object(diagnostic, "_launch", return_value=setup_failure):
            record = diagnostic.run_one(case)
        self.assertEqual(record["status"], "setup-abnormal-termination")
        self.assertTrue(record["worker_ready"])
        self.assertFalse(record["target_entered"])

    def test_report_binds_actual_binary_documents_and_complete_corpus(self):
        case = self.case()
        binding = {
            name: {
                "module": name,
                "binary": {"sha256": character * 64},
                "loaded_binary": {"path": f"/verified/{name}", "sha256": character * 64},
            }
            for name, character in (("_bch_native", "a"), ("_pke_native", "b"))
        }

        def one(case, timeout):
            return {
                "case": case.document(), "case_sha256": case.sha256,
                "status": "returned", "outcome": {"status": "returned"},
                "binding": {case.module: binding[case.module]},
            }

        with patch.object(diagnostic, "native_bindings", return_value=binding), patch.object(diagnostic, "run_one", side_effect=one):
            report = diagnostic.run_diagnostic([case])
        self.assertEqual(report["status"], "diagnostic-only")
        self.assertEqual(report["binaries"], binding)
        self.assertEqual(report["corpus_sha256"], diagnostic.corpus_sha256([case]))
        self.assertEqual(
            report["binary_sha256"],
            hashlib.sha256(diagnostic._canonical(binding)).hexdigest(),
        )
        self.assertTrue(report["binary_bindings_match"])
        self.assertTrue(report["diagnostic_complete"])
        self.assertEqual(report["crash_count"], 0)
        self.assertIn("not a memory-safety", report["zero_crash_meaning"])

    def test_cli_writes_new_report_without_overwriting_evidence(self):
        report = {
            "schema": diagnostic.SCHEMA, "status": "diagnostic-only", "case_count": 1,
            "corpus_sha256": "aa", "binary_sha256": "bb", "crash_count": 0,
            "harness_error_count": 0, "unexpected_exception_count": 0,
            "diagnostic_complete": True,
        }
        with tempfile.TemporaryDirectory() as directory, patch.object(diagnostic, "run_diagnostic", return_value=report):
            output = Path(directory) / "report.json"
            with redirect_stdout(io.StringIO()):
                self.assertEqual(diagnostic.main(["--output", str(output), "--random-cases", "0"]), 0)
            self.assertEqual(json.loads(output.read_text(encoding="utf-8")), report)
            with self.assertRaises(FileExistsError):
                diagnostic.main(["--output", str(output), "--random-cases", "0"])
            self.assertFalse(list(Path(directory).glob(".report.json-*")))


if __name__ == "__main__":
    unittest.main()
