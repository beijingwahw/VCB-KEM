import hashlib
import json
from pathlib import Path
import unittest
from unittest.mock import patch

from analysis import bch_native_timing as timing
from analysis import side_channel as common


class BCHNativeTimingTests(unittest.TestCase):
    def test_native_results_do_not_overwrite_historical_measurements(self):
        self.assertEqual(timing.CSV_PATH.name, "bch-native-timing.csv")
        self.assertEqual(timing.JSON_PATH.name, "bch-native-timing.json")
        self.assertNotEqual(timing.CSV_PATH, common.CSV_PATH)
        self.assertNotEqual(timing.JSON_PATH, common.JSON_PATH)
        self.assertIn("not a constant-time certification", timing.__doc__)
        self.assertTrue(any("nonsignificance" in item for item in timing.LIMITATIONS))

    def test_native_source_and_loaded_binary_are_bound(self):
        sources = timing._source_hashes()
        for path in timing.SOURCE_PATHS:
            with self.subTest(path=path):
                self.assertEqual(
                    sources[path],
                    hashlib.sha256((timing.ROOT / path).read_bytes()).hexdigest(),
                )
        binary = timing._native_binary()
        loaded_path = Path(timing.bch._native_module().__file__).resolve()
        self.assertEqual(binary["sha256"], hashlib.sha256(loaded_path.read_bytes()).hexdigest())
        self.assertEqual(binary["build"]["loaded_binary"]["path"], str(loaded_path))
        self.assertTrue(binary["build"]["compiler"]["argv"])
        self.assertTrue(binary["path"].endswith((".pyd", ".so")))

    def test_micro_statistics_preserve_block_and_comparison_schema(self):
        records = []
        sequence = 0
        for round_index in range(2):
            for category_index, category in enumerate(common.MICRO_CATEGORIES):
                for block in range(2):
                    records.append(
                        common.TimingRecord(
                            measurement="decode_block",
                            category=category,
                            block=block,
                            round=round_index,
                            order=sequence % 8,
                            sequence=sequence,
                            elapsed_ns=1000 + category_index * 10 + block,
                            semantic_check="test",
                            output_ok=True,
                            output_sha256="00",
                            expected_sha256="00",
                            operation_id=f"decode_block.{category}.{block}",
                        )
                    )
                    sequence += 1
        result = timing.build_statistics(records, permutations=20, seed=12345)
        for category in common.MICRO_CATEGORIES:
            with self.subTest(category=category):
                self.assertEqual(result["decode_block"][category]["count"], 4)
                self.assertEqual(
                    result["decode_block_by_block"][category]["0"]["count"], 2
                )
                self.assertEqual(
                    result["decode_block_by_block"][category]["1"]["count"], 2
                )
        self.assertEqual(
            tuple(result["decode_block_bch0_vs"]),
            common.MICRO_CATEGORIES[1:],
        )
        self.assertEqual(
            result["decode_block_bch0_vs"]["BCH16"]["label_permutation"][
                "p_value_resolution"
            ],
            1 / 21,
        )
        json.dumps(result, allow_nan=False)


class ReleaseBCHStatisticsTests(unittest.TestCase):
    @staticmethod
    def records():
        records = []
        sequence = 0
        weight_pairs = [
            *((weight, weight) for weight in common.RELEASE_BCH_WEIGHTS),
            *common.RELEASE_MIXED_WEIGHT_PAIRS,
        ]
        for round_index in range(4):
            for key_index in range(2):
                for weights in weight_pairs:
                    fixture_id = f"key-{key_index}:bch-{weights[0]}-{weights[1]}"
                    for block, weight in enumerate(weights):
                        records.append(common.TimingRecord(
                            measurement="decode_block",
                            category=f"BCH{weight}",
                            block=block,
                            round=round_index,
                            order=sequence % 28,
                            sequence=sequence,
                            elapsed_ns=1000 + weight * 5 + block * 2 + round_index + key_index,
                            semantic_check="synthetic",
                            output_ok=True,
                            output_sha256="00",
                            expected_sha256="00",
                            operation_id=f"decode:{fixture_id}:{block}",
                            elapsed_cycles=2000 + weight * 7 + block + round_index,
                            corpus_id="corpus-bch",
                            key_id=f"key-{key_index}",
                            fixture_id=fixture_id,
                            round_id=f"corpus-bch:round-{round_index}",
                            block_id=f"{fixture_id}:block-{block}",
                            stratum_id=f"BCH{weight}:block{block}",
                        ))
                        sequence += 1
        return records

    def test_bch15_mixed_weights_strata_holm_and_bootstrap(self):
        records = self.records()
        result = timing.build_statistics(
            records, permutations=20, seed=12345, bootstrap_resamples=50
        )
        self.assertEqual(
            tuple(result["decode_block"]),
            tuple(f"BCH{weight}" for weight in common.RELEASE_BCH_WEIGHTS),
        )
        self.assertEqual(result["decode_block_by_block"]["BCH15"]["0"]["count"], 8)
        self.assertEqual(result["decode_block_by_block"]["BCH15"]["1"]["count"], 16)
        self.assertEqual(result["multiple_comparison"]["family_size"], 4)
        self.assertEqual(result["stratified_multiple_comparison"]["family_size"], 8)
        for comparison in result["decode_block_bch0_vs"].values():
            self.assertIn("cluster_bootstrap", comparison)
            self.assertIn("round_label_permutation", comparison)
            self.assertIn("holm", comparison)
            self.assertEqual(comparison["paired_round_cluster_count"], 4)
        self.assertEqual(
            tuple(result["decode_block_stratified_bch0_vs"]),
            ("0", "1"),
        )
        self.assertTrue(result["positive_control"]["offset_recovered"])
        self.assertFalse(result["positive_control"]["included_in_measured_records"])
        self.assertEqual(result["input_accounting"]["distinct_key_count"], 2)
        self.assertEqual(result["input_accounting"]["distinct_input_count"], 28)
        self.assertEqual(result["input_accounting"]["repeated_measurement_count"], 84)
        json.dumps(result, allow_nan=False)

    def test_synthetic_operations_are_permuted_within_round_and_fully_identified(self):
        entry = common.ReleaseEntry(
            key_id="key-schedule",
            message_id="message-schedule",
            evaluation=None,
            decaps_fixtures=(),
            controlled_fixtures=(),
        )
        corpus = common.ReleaseCorpus(
            corpus_id="corpus-schedule",
            seed=1,
            entries=(entry,),
            setup_seconds=0,
        )
        operations = [
            common.TimedOperation(
                measurement="decode_block",
                category=f"BCH{weight}",
                block=0,
                function=lambda: (b"", True),
                expected=(b"", True),
                semantic="synthetic",
                corpus_id=corpus.corpus_id,
                key_id=entry.key_id,
                fixture_id=f"fixture-{weight}",
                stratum_id=f"BCH{weight}:block0",
            )
            for weight in (0, 1, 15, 16)
        ]
        with (
            patch.object(common, "release_operations", return_value=operations),
            patch.object(common, "release_operation_counts", return_value={"bch_per_round": 4}),
        ):
            first = timing.run_decode_measurements(corpus, 2, 0, schedule_seed=77)
            second = timing.run_decode_measurements(corpus, 2, 0, schedule_seed=77)
        def schedule(records):
            return tuple(
                tuple(
                    record.fixture_id
                    for record in sorted(
                        (item for item in records if item.round == round_index),
                        key=lambda item: item.order,
                    )
                )
                for round_index in range(2)
            )
        self.assertEqual(schedule(first), schedule(second))
        self.assertNotEqual(schedule(first)[0], schedule(first)[1])
        for round_index in range(2):
            selected = [record for record in first if record.round == round_index]
            self.assertEqual(len(selected), 4)
            self.assertEqual({record.fixture_id for record in selected}, {f"fixture-{weight}" for weight in (0, 1, 15, 16)})
            self.assertEqual({record.order for record in selected}, {0, 1, 2, 3})
        self.assertTrue(all(record.output_ok for record in first))
        self.assertTrue(all(record.corpus_id == "corpus-schedule" for record in first))
        self.assertTrue(all(record.key_id == "key-schedule" for record in first))
        self.assertEqual(first[0].round_id, "corpus-schedule:round-000000")
        self.assertEqual(first[0].block_id, f"{first[0].fixture_id}:block-0")


if __name__ == "__main__":
    unittest.main()
