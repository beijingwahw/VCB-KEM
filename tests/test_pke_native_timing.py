import hashlib
import json
from pathlib import Path
import unittest

from analysis import pke_native_timing as timing
from analysis import side_channel as common


class PKENativeTimingTests(unittest.TestCase):
    def test_native_results_do_not_overwrite_historical_measurements(self):
        self.assertEqual(timing.CSV_PATH.name, "pke-native-timing.csv")
        self.assertEqual(timing.JSON_PATH.name, "pke-native-timing.json")
        self.assertNotEqual(timing.CSV_PATH, common.CSV_PATH)
        self.assertNotEqual(timing.JSON_PATH, common.JSON_PATH)
        self.assertIn("not a constant-time certification", timing.__doc__)
        self.assertTrue(any("Nonsignificance" in item for item in timing.LIMITATIONS))
        self.assertEqual(
            timing.CATEGORIES,
            tuple(
                category for category in timing.REQUESTED_CATEGORIES
                if category in common.KEM_CATEGORIES
            ),
        )

    def test_native_sources_and_loaded_binaries_are_bound(self):
        sources = timing._source_hashes()
        self.assertEqual(set(sources), set(timing.SOURCE_PATHS))
        for path in timing.SOURCE_PATHS:
            with self.subTest(path=path):
                expected = hashlib.sha256((timing.ROOT / path).read_bytes()).hexdigest()
                self.assertEqual(sources[path], expected)
        binaries = timing._native_binaries()
        self.assertEqual(set(binaries), {"pke", "bch"})
        modules = {"pke": timing.pke, "bch": timing.bch}
        for name, binary in binaries.items():
            with self.subTest(binary=name):
                loaded_path = Path(modules[name]._native_module().__file__).resolve()
                self.assertEqual(
                    binary["sha256"],
                    hashlib.sha256(loaded_path.read_bytes()).hexdigest(),
                )
                self.assertTrue(binary["path"].endswith((".pyd", ".so")))

    def test_decaps_statistics_preserve_comparison_schema(self):
        records = []
        sequence = 0
        for round_index in range(2):
            for category_index, category in enumerate(timing.CATEGORIES):
                records.append(
                    common.TimingRecord(
                        measurement="decaps",
                        category=category,
                        block=None,
                        round=round_index,
                        order=category_index,
                        sequence=sequence,
                        elapsed_ns=1000 + category_index * 10 + round_index,
                        semantic_check="test",
                        output_ok=True,
                        output_sha256="00",
                        expected_sha256="00",
                        operation_id=f"decaps:{category}",
                    )
                )
                sequence += 1
        result = timing.build_statistics(records, permutations=20, seed=12345)
        self.assertEqual(result["units"], "ns")
        self.assertEqual(tuple(result["decaps"]), timing.CATEGORIES)
        for category in timing.CATEGORIES:
            with self.subTest(category=category):
                self.assertEqual(result["decaps"][category]["count"], 2)
        self.assertEqual(
            tuple(result["decaps_valid_vs"]),
            timing.CATEGORIES[1:],
        )
        comparison = result["decaps_valid_vs"][timing.CATEGORIES[1]]
        self.assertEqual(comparison["baseline"], "valid")
        self.assertEqual(comparison["other"], timing.CATEGORIES[1])
        self.assertEqual(
            comparison["label_permutation"]["p_value_resolution"],
            1 / 21,
        )
        self.assertIn("welch", comparison)
        self.assertIn("rank_biserial_correlation", comparison)
        json.dumps(result, allow_nan=False)


class ReleasePKEStatisticsTests(unittest.TestCase):
    @staticmethod
    def records():
        specifications = (
            ("valid", 1),
            ("random-invalid", 1),
            ("tampered-u", 2),
            ("tampered-v", 2),
            ("BCH1", 1),
            ("BCH15", 1),
            ("BCH16", 1),
            ("BCH17", 1),
            ("BCH-mixed", 2),
        )
        records = []
        sequence = 0
        for round_index in range(4):
            for key_index in range(2):
                for category, fixture_count in specifications:
                    for fixture_index in range(fixture_count):
                        fixture_id = f"key-{key_index}:{category}-{fixture_index}"
                        records.append(common.TimingRecord(
                            measurement="decaps",
                            category=category,
                            block=None,
                            round=round_index,
                            order=sequence % 24,
                            sequence=sequence,
                            elapsed_ns=1000 + sequence % 24 + round_index,
                            semantic_check="synthetic",
                            output_ok=True,
                            output_sha256="00",
                            expected_sha256="00",
                            operation_id=f"decaps:{fixture_id}",
                            elapsed_cycles=3000 + sequence % 24 + round_index,
                            corpus_id="corpus-pke",
                            key_id=f"key-{key_index}",
                            fixture_id=fixture_id,
                            round_id=f"corpus-pke:round-{round_index}",
                        ))
                        sequence += 1
        return records

    def test_multi_fixture_corpus_holm_bootstrap_and_positive_control(self):
        records = self.records()
        result = timing.build_statistics(
            records, permutations=20, seed=12345, bootstrap_resamples=50
        )
        self.assertEqual(result["decaps"]["valid"]["count"], 8)
        self.assertEqual(result["decaps"]["tampered-u"]["count"], 16)
        self.assertEqual(result["decaps"]["BCH-mixed"]["count"], 16)
        self.assertIn("BCH15", result["decaps_valid_vs"])
        self.assertEqual(result["multiple_comparison"]["family_size"], 8)
        self.assertTrue(result["multiple_comparison"]["preregistered"])
        for comparison in result["decaps_valid_vs"].values():
            self.assertEqual(comparison["paired_round_cluster_count"], 4)
            self.assertIn("cluster_bootstrap", comparison)
            self.assertIn("holm", comparison)
        self.assertTrue(result["positive_control"]["offset_recovered"])
        self.assertEqual(result["input_accounting"]["distinct_key_count"], 2)
        self.assertEqual(result["input_accounting"]["distinct_fixture_count"], 24)
        self.assertEqual(result["input_accounting"]["repeated_measurement_count"], 72)
        json.dumps(result, allow_nan=False)


if __name__ == "__main__":
    unittest.main()
