"""Regression coverage for replaying finite public-vector diagnostics."""

import json
from pathlib import Path
import unittest

from analysis import side_channel as common, side_channel_contract as contract


class SideChannelContractTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.result = contract.verify()
        cls.ev = common.build_evaluation()

    def test_checked_in_reports_bind_counts_and_semantics(self):
        self.assertEqual(contract.encoded(self.result), contract.CONTRACT.read_bytes())
        self.assertEqual(self.result["status"], "diagnostic-only")
        self.assertEqual(self.result["records"], {"bch": 3072, "pke": 2688, "total": 5760})
        self.assertEqual(self.result["p_value_resolution"], "1/4001")
        self.assertEqual(self.result["semantic_outputs"], {"bch": True, "pke": True})
        proof = json.loads(Path("analysis/results/qrom-lean.json").read_bytes())
        self.assertEqual(proof["timing_contract_sha256"], contract.digest(contract.CONTRACT.read_bytes()))
        self.assertEqual(proof["formal_sha256"]["SideChannel.lean"], self.result["formal_sha256"])
        theorems = [v for k, v in proof["checked_axioms"].items() if k.startswith("VCB.SideChannel.")]
        self.assertEqual(theorems, [[]] * 7)

    def test_holm_metadata_is_preregistered(self):
        self.assertEqual(self.result["holm_preregistered"], {"bch": True, "pke": True})
        for run in self.result["runs"].values():
            self.assertEqual([len(g) for g in run["bch"]["holm_numerators"]], [3, 6])
            self.assertEqual([len(g) for g in run["pke"]["holm_numerators"]], [6])

    def test_csv_rejects_missing_extra_reordered_and_false_success(self):
        data = (contract.RESULTS / "pke-native-timing.csv").read_bytes()
        ops = [op for op in common._operations(self.ev) if op.measurement == "decaps"]
        lines = data.splitlines(keepends=True)
        digest = lines[1].split(b",")[9]
        for mutation in (b"".join(lines[:-1]), data + lines[-1],
                         b"".join([lines[0], lines[2], lines[1], *lines[3:]]),
                         data.replace(digest, b"0" * 64)):
            with self.assertRaises(ValueError):
                contract.read_records(mutation, ops)

    def test_rejects_false_adjusted_probability(self):
        report = json.loads((contract.RESULTS / "pke-native-timing.json").read_bytes())
        stats = report["statistics"]
        family = list(stats["decaps_valid_vs"].values())
        family[0]["holm"]["adjusted_p_value"] = -1.0
        with self.assertRaisesRegex(ValueError, "Holm"):
            contract.family_data(family, stats["multiple_comparison"], 6)

    def test_inputs_are_distinct_and_reference_answers_match(self):
        cases = self.ev.decaps_fixtures
        self.assertEqual(tuple(f.category for f in cases), common.KEM_CATEGORIES)
        self.assertEqual(len({f.ciphertext for f in cases}), 7)
        for operation in common._operations(self.ev):
            self.assertEqual(operation.function(), operation.expected)

    def test_release_keys_and_round_ids(self):
        corpus = common.build_release_corpus(key_count=1, messages_per_key=2)
        first, second = corpus.entries
        self.assertEqual(first.evaluation.ek, second.evaluation.ek)
        self.assertNotEqual(first.evaluation.message, second.evaluation.message)
        ops = common.release_operations(corpus)
        self.assertEqual(len({op.operation_id for op in ops}), 52)
        op = ops[0]
        records = [common._record_for_operation(op, r, 0, r, 10, op.expected, True) for r in (0, 1)]
        self.assertNotEqual(records[0].round_id, records[1].round_id)

    def test_paired_statistics_are_computed_on_synthetic_data(self):
        def row(category, index, ns):
            return common.TimingRecord("sample", category, None, index, 0, index, ns, "ok", True, "", "", category)
        rows = [row(k, i, 10 + i + delta) for i in range(12) for k, delta in (("a", 0), ("b", 4))]
        result = common.compare_timing_records(rows, "sample", "a", "b", 30, 7, bootstrap_resamples=50)
        self.assertEqual(result["cluster_bootstrap"]["ci95"], [4.0, 4.0])
        self.assertEqual(result["difference"], 4)
        self.assertNotEqual(result["welch"]["p_value"], result["label_permutation"]["p_value"])
        self.assertAlmostEqual(result["rank_biserial_correlation"], 80 / 144)
        self.assertEqual(result["round_label_permutation"]["p_value"], 1 / 31)
        with self.assertRaisesRegex(ValueError, "paired rounds"):
            common.compare_timing_records(rows[:-1], "sample", "a", "b", 30, 7)


if __name__ == "__main__":
    unittest.main()
