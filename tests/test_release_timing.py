import hashlib
import json
from pathlib import Path
from types import SimpleNamespace
import tempfile
import unittest
from unittest.mock import patch
import zipfile

from analysis import release_timing
from analysis import side_channel as common


def _record(
    measurement,
    category,
    block,
    sequence,
    cycles,
    round_index=None,
    corpus_id=None,
    key_id=None,
    fixture_id=None,
):
    actual_round = sequence % 2 if round_index is None else round_index
    round_id = (
        f"{corpus_id}:{'lifecycle-' if measurement == 'lifecycle' else ''}round-{actual_round}"
        if corpus_id is not None
        else None
    )
    fixture_id = fixture_id or (f"{key_id}:{category}" if key_id is not None else None)
    return common.TimingRecord(
        measurement=measurement,
        category=category,
        block=block,
        round=actual_round,
        order=sequence,
        sequence=sequence,
        elapsed_ns=100 + sequence,
        semantic_check="synthetic",
        output_ok=True,
        output_sha256="00",
        expected_sha256="00",
        operation_id=f"{measurement}:{fixture_id or category}:{block}",
        elapsed_cycles=cycles,
        corpus_id=corpus_id,
        key_id=key_id,
        fixture_id=fixture_id,
        round_id=round_id,
        block_id=(
            f"{fixture_id}:block-{block}"
            if fixture_id is not None and block is not None
            else None
        ),
        stratum_id=f"{category}:block{block}" if block is not None else None,
    )


def _native_fixture(archive: Path):
    modules = {}
    metadata_by_path = {}
    with zipfile.ZipFile(archive, "w") as application:
        for index, (alias, module_name) in enumerate(
            (("bch", "_bch_native"), ("pke", "_pke_native")),
            start=1,
        ):
            content = f"{alias}-native-content".encode()
            content_hash = hashlib.sha256(content).hexdigest()
            python_id = str(index) * 64
            filename = f"{module_name}.pyd"
            document = {
                "schema": "vcb-native-build-v1",
                "module": module_name,
                "target": {"ext_suffix": ".pyd"},
                "python_sha256": python_id,
                "source": {"name": f"{module_name}.c", "sha256": "ab" * 32},
                "binary": {"filename": filename, "sha256": content_hash},
            }
            raw = json.dumps(document, sort_keys=True).encode()
            (archive.parent / f"{module_name}.json").write_bytes(raw)
            (archive.parent / filename).write_bytes(content)
            protected = (
                archive.parent
                / "protected"
                / f"{module_name}-{python_id[:16]}-{content_hash}"
                / filename
            )
            protected.parent.mkdir(parents=True)
            protected.write_bytes(content)
            application.writestr(f"vcb_kem/{module_name}.json", raw)
            module = SimpleNamespace(__file__=str(protected))
            modules[alias] = module
            metadata_by_path[str(protected.resolve())] = document | {
                "manifest_sha256": hashlib.sha256(raw).hexdigest(),
                "loaded_binary": {
                    "path": str(protected),
                    "sha256": content_hash,
                    "source": "verified-per-user-copy",
                },
            }

    def metadata(module):
        return metadata_by_path[str(Path(module.__file__).resolve())]

    return modules, metadata


def _release_record_sets():
    bch_records = []
    pke_records = []
    lifecycle = []
    sequence = 0
    weight_pairs = [
        *((weight, weight) for weight in common.RELEASE_BCH_WEIGHTS),
        *common.RELEASE_MIXED_WEIGHT_PAIRS,
    ]
    for round_index in range(2):
        for key_index in range(2):
            key_id = f"key-{key_index}"
            for weights in weight_pairs:
                fixture_id = f"{key_id}:bch-{weights[0]}-{weights[1]}"
                for block, weight in enumerate(weights):
                    bch_records.append(_record(
                        "decode_block",
                        f"BCH{weight}",
                        block,
                        sequence,
                        2000 + sequence,
                        round_index,
                        "corpus-test",
                        key_id,
                        fixture_id,
                    ))
                    sequence += 1
    sequence = 0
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
    for round_index in range(2):
        for key_index in range(2):
            key_id = f"key-{key_index}"
            for category, count in specifications:
                for fixture_index in range(count):
                    pke_records.append(_record(
                        "decaps",
                        category,
                        None,
                        sequence,
                        3000 + sequence,
                        round_index,
                        "corpus-test",
                        key_id,
                        f"{key_id}:{category}-{fixture_index}",
                    ))
                    sequence += 1
    sequence = 0
    for round_index in range(2):
        for category in (
            "keygen", "encaps", "encrypt", "decrypt",
            "derive_coins", "derive_key", "bch_encode",
        ):
            lifecycle.append(_record(
                "lifecycle",
                category,
                None,
                sequence,
                4000 + sequence,
                round_index,
                "corpus-test",
                "key-0",
                f"key-0:lifecycle:{category}",
            ))
            sequence += 1
    return bch_records, pke_records, lifecycle


class CycleMetricTests(unittest.TestCase):
    def test_digest_supports_structured_outputs_without_exposing_them(self):
        first = release_timing._digest_output((b"secret", [b"output", True]))
        second = release_timing._digest_output((b"secret", [b"output", True]))
        self.assertEqual(first, second)
        self.assertEqual(len(first), 64)
        self.assertNotEqual(first, release_timing._digest_output((b"secret", [b"output", False])))
        with self.assertRaises(TypeError):
            release_timing._digest_output(object())

    def test_cycle_statistics_use_explicit_metric(self):
        records = [
            _record("decode_block", category, block, index, 1000 + index * 17)
            for index, (category, block) in enumerate(
                (category, block)
                for category in common.MICRO_CATEGORIES
                for block in (0, 1)
                for _ in range(2)
            )
        ]
        selected = common._samples(records, "decode_block", "BCH1", metric="elapsed_cycles")
        self.assertEqual(len(selected), 4)
        self.assertNotEqual(selected, common._samples(records, "decode_block", "BCH1"))
        with self.assertRaises(ValueError):
            common._samples(records, "decode_block", "BCH1", metric="tsc")
        missing = _record("decode_block", "BCH1", 0, 0, None)
        with self.assertRaises(ValueError):
            common._samples([missing], "decode_block", "BCH1", metric="elapsed_cycles")
        comparison = common._compare("a", "b", [1, 2], [2, 3], 20, 123, metric="elapsed_cycles")
        self.assertIn("elapsed_cycles", comparison["direction"])


class ReleaseMeasurementTests(unittest.TestCase):
    def test_report_retains_records_counter_and_actual_binary_binding(self):
        with tempfile.TemporaryDirectory() as directory:
            archive = Path(directory) / "vcb-kem.pyz"
            modules, metadata = _native_fixture(archive)
            bch_records, pke_records, lifecycle = _release_record_sets()
            entries = [
                SimpleNamespace(
                    key_id=f"key-{index}",
                    message_id=f"key-{index}:message-0",
                    evaluation=object(),
                )
                for index in range(2)
            ]
            corpus = SimpleNamespace(
                corpus_id="corpus-test",
                schema=common.RELEASE_CORPUS_SCHEMA,
                seed=123,
                entries=entries,
            )

            class Counter:
                def __init__(self, cpu):
                    self.value = 0

                def __enter__(self):
                    return self

                def __exit__(self, *arguments):
                    return False

                def read(self):
                    self.value += 11
                    return self.value

                def metadata(self):
                    return {"affinity_restored": True, "counter": {"units": "core_cycles"}}

            with (
                patch("analysis.cpu_cycles.CycleCounter", Counter),
                patch("analysis.side_channel.build_release_corpus", return_value=corpus),
                patch("analysis.side_channel.fixture_document", return_value={
                    "schema": common.RELEASE_CORPUS_SCHEMA,
                    "corpus_id": "corpus-test",
                    "key_count": 2,
                    "message_count": 2,
                }),
                patch("analysis.bch_native_timing.run_decode_measurements", return_value=bch_records),
                patch("analysis.pke_native_timing.run_decaps_measurements", return_value=pke_records),
                patch("vcb_kem.bch._native_module", return_value=modules["bch"]),
                patch("vcb_kem.pke._native_module", return_value=modules["pke"]),
                patch.object(release_timing, "_lifecycle", return_value=lifecycle),
                patch("vcb_kem._native.native_metadata", side_effect=metadata),
            ):
                result = release_timing.measure(
                    archive, 2, 20, 2, bootstrap_resamples=20
                )
            self.assertTrue(result["passed"])
            self.assertEqual(result["schema"], "vcb-release-cpu-cycles-v2")
            self.assertEqual(len(result["records"]), 118)
            self.assertEqual(result["parameters"]["expected_records"], 118)
            self.assertEqual(result["record_accounting"]["distinct_key_count"], 2)
            self.assertEqual(result["statistics"]["bch"]["cycles"]["units"], "core_cycles")
            self.assertEqual(result["statistics"]["pke_fo"]["ns"]["units"], "ns")
            self.assertEqual(result["statistics"]["lifecycle"]["cycles"]["keygen"]["count"], 2)
            self.assertTrue(result["statistics"]["bch"]["ns"]["multiple_comparison"]["preregistered"])
            self.assertTrue(result["statistics"]["pke_fo"]["cycles"]["positive_control"]["offset_recovered"])
            self.assertFalse(result["counter"]["overhead"]["subtracted_from_operation_samples"])
            self.assertTrue(result["counter"]["affinity_restored"])
            self.assertEqual(
                result["archive"]["sha256"],
                hashlib.sha256(archive.read_bytes()).hexdigest(),
            )
            validation = release_timing.validate_report(
                result, archive, iterations=2, lifecycle_iterations=2,
                key_count=2, messages_per_key=1,
            )
            self.assertTrue(validation["passed"])
            self.assertEqual(validation["records"], 118)
            incomplete = json.loads(json.dumps(result))
            incomplete["records"].pop()
            with self.assertRaisesRegex(RuntimeError, "expected 118"):
                release_timing.validate_report(incomplete)
            json.dumps(result, allow_nan=False)

    def test_expected_record_count_and_legacy_report_validation(self):
        self.assertEqual(release_timing.expected_record_count(), 6768)
        self.assertEqual(release_timing.expected_record_count(2, 2), 118)
        self.assertEqual(
            release_timing.expected_release_record_count(2, 2, 1, 2),
            118,
        )
        records = [
            _record("decode_block", category, block, index, 2000 + index)
            for index, (category, block) in enumerate(
                (category, block)
                for category in common.MICRO_CATEGORIES
                for block in (0, 1)
                for _ in range(2)
            )
        ]
        records += [
            _record("decaps", category, None, index, 3000 + index)
            for index, category in enumerate(
                category for category in common.KEM_CATEGORIES for _ in range(2)
            )
        ]
        records += [
            _record("lifecycle", category, None, index, 4000 + index)
            for index, category in enumerate(
                category
                for category in (
                    "keygen", "encaps", "encrypt", "decrypt",
                    "derive_coins", "derive_key", "bch_encode",
                )
                for _ in range(2)
            )
        ]
        legacy = {
            "schema": "vcb-release-cpu-cycles-v1",
            "passed": True,
            "parameters": {
                "iterations_per_bch_and_decaps_category": 2,
                "lifecycle_iterations_per_operation": 2,
            },
            "records": [dict(record.__dict__) for record in records],
            "counter": {
                "affinity_restored": True,
                "counter": {"units": "core_cycles"},
            },
        }
        validation = release_timing.validate_release_report(legacy)
        self.assertEqual(validation["records"], 44)
        from scripts import build as build_script

        with self.assertRaisesRegex(RuntimeError, "required v2 measurement contract"):
            build_script._validate_cycle_sample_set(legacy)
        self.assertEqual(validation["key_count"], 1)

    def test_native_binding_rejects_path_source_hash_and_manifest_tampering(self):
        with tempfile.TemporaryDirectory() as directory:
            archive = Path(directory) / "vcb-kem.pyz"
            modules, metadata = _native_fixture(archive)
            module = modules["bch"]
            document = metadata(module)
            release_timing._validate_native_binding(
                archive, "_bch_native", module, document
            )
            with patch.object(module, "__file__", str(archive.parent / "other.pyd")):
                with self.assertRaisesRegex(RuntimeError, "actual native module path"):
                    release_timing._validate_native_binding(
                        archive, "_bch_native", module, document
                    )
            for field, value in (
                ("source", "direct-release-path"),
                ("path", str(archive.parent / "_bch_native.pyd")),
                ("sha256", "00" * 32),
            ):
                with self.subTest(field=field):
                    changed = document | {
                        "loaded_binary": document["loaded_binary"] | {field: value}
                    }
                    with self.assertRaises(RuntimeError):
                        release_timing._validate_native_binding(
                            archive, "_bch_native", module, changed
                        )
            with self.assertRaisesRegex(RuntimeError, "manifest hash"):
                release_timing._validate_native_binding(
                    archive,
                    "_bch_native",
                    module,
                    document | {"manifest_sha256": "00" * 32},
                )
            manifest = archive.parent / "_bch_native.json"
            original = manifest.read_bytes()
            manifest.write_bytes(original + b"\n")
            with self.assertRaisesRegex(RuntimeError, "manifests differ"):
                release_timing._validate_native_binding(
                    archive, "_bch_native", module, document
                )
            manifest.write_bytes(original)
            protected = Path(document["loaded_binary"]["path"])
            original_binary = protected.read_bytes()
            protected.write_bytes(b"tampered")
            with self.assertRaisesRegex(RuntimeError, "actual loaded native hash"):
                release_timing._validate_native_binding(
                    archive, "_bch_native", module, document
                )
            protected.write_bytes(original_binary)


if __name__ == "__main__":
    unittest.main()
