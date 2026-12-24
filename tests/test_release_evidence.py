import copy
import json
from pathlib import Path
import tempfile
import unittest

from analysis import side_channel as common
from scripts import build, evidence, release, release_evidence
from vcb_kem import _native


def prepare_workspace(stage: Path) -> None:
    paths = set(release_evidence.timing_source_paths()) | set(evidence.TOOLS.values())
    for relative in sorted(paths):
        path = stage / "workspace" / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        if not path.exists():
            path.write_text(f"test source: {relative}\n", encoding="utf-8")


def _loaded(module: str, context: dict) -> dict:
    record = context["native"][module]
    directory = f"{module}-{record['python_sha256'][:16]}-{record['binary']['sha256']}"
    return {
        "path": f"protected/{directory}/{record['binary']['path']}",
        "sha256": record["binary"]["sha256"],
        "source": "verified-per-user-copy",
    }


def _metadata(module: str, context: dict, manifest: dict) -> dict:
    record = context["native"][module]
    return {
        "module": module,
        "manifest_sha256": record["manifest"]["sha256"],
        "target": context["abi"],
        "python_sha256": record["python_sha256"],
        "compiler": context["toolchain"][module],
        "source": manifest["source"],
        "binary": {
            "filename": record["binary"]["path"],
            "sha256": record["binary"]["sha256"],
        },
        "loaded_binary": _loaded(module, context),
    }


def _native_audit(context: dict, manifests: dict) -> dict:
    sources = {}
    machines = {}
    metadata = {}
    for module in evidence.MODULES:
        metadata[module] = _metadata(module, context, manifests[module])
        sources[module] = {
            "module": module,
            "passed": True,
            "violations": [],
            "sha256": manifests[module]["source"]["sha256"],
            "functions": {
                "sensitive": {
                    "secret_lines": [10],
                    "required_cleanup_lines": [20],
                    "secure_zero_calls": [{
                        "required": True,
                        "complete": True,
                        "length_evidence": {"passed": True},
                    }],
                },
            },
            "focused_checks": [{"passed": True}] if module == "_pke_native" else [],
        }
        machines[module] = {
            "module": module,
            "passed": True,
            "violations": [],
            "binary": {"sha256": context["native"][module]["binary"]["sha256"]},
            "architecture": {"passed": True},
            "functions": {
                "sensitive": {
                    "instruction_count": 1,
                    "source_lines": [10],
                    "necessary_source_coverage": [],
                },
            },
            "source_line_map": {"10": {"exact": True, "addresses": ["0x1"]}},
            "secure_zero_evidence": [{
                "passed": True,
                "source_cleanup_complete": True,
            }],
            "secure_zero_body_evidence": {
                "passed": True,
                "zero_store_addresses": ["0x1"],
            },
            "critical_call_evidence": (
                [{"passed": True}] if module == "_pke_native" else []
            ),
        }
    return {
        "schema": release_evidence.NATIVE_AUDIT_SCHEMA,
        "passed": True,
        "errors": [],
        "tool": context["tools"]["native_audit"],
        "artifacts": {
            module: context["native"][module]["binary"]["sha256"]
            for module in evidence.MODULES
        },
        "provenance": {
            "passed": True,
            "violations": [],
            "archive": {
                "path": "vcb-kem.pyz",
                "sha256": context["archive"]["sha256"],
            },
            "modules": metadata,
        },
        "source_analysis": sources,
        "machine_code": machines,
    }


def _record(
    measurement: str,
    category: str,
    block: int | None,
    round_index: int,
    key_id: str,
    fixture_id: str,
    sequence: int,
) -> dict:
    lifecycle = measurement == "lifecycle"
    return {
        "measurement": measurement,
        "category": category,
        "block": block,
        "round": round_index,
        "order": sequence,
        "sequence": sequence,
        "elapsed_ns": 100 + sequence,
        "elapsed_cycles": 200 + sequence,
        "output_ok": True,
        "corpus_id": "corpus-test",
        "key_id": key_id,
        "fixture_id": fixture_id,
        "round_id": f"corpus-test:{'lifecycle-' if lifecycle else ''}round-{round_index}",
        "block_id": (
            f"{fixture_id}:block-{block}"
            if measurement == "decode_block" and block is not None
            else None
        ),
    }


def _cycle_records() -> list[dict]:
    records = []
    sequence = 0
    weight_pairs = [
        *((weight, weight) for weight in common.RELEASE_BCH_WEIGHTS),
        *common.RELEASE_MIXED_WEIGHT_PAIRS,
    ]
    for round_index in range(128):
        for key_index in range(2):
            key_id = f"key-{key_index}"
            for weights in weight_pairs:
                fixture_id = f"{key_id}:bch-{weights[0]}-{weights[1]}"
                for block, weight in enumerate(weights):
                    records.append(_record(
                        "decode_block", f"BCH{weight}", block, round_index,
                        key_id, fixture_id, sequence,
                    ))
                    sequence += 1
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
    for round_index in range(128):
        for key_index in range(2):
            key_id = f"key-{key_index}"
            for category, count in specifications:
                for fixture_index in range(count):
                    records.append(_record(
                        "decaps", category, None, round_index, key_id,
                        f"{key_id}:{category}-{fixture_index}", sequence,
                    ))
                    sequence += 1
    for round_index in range(16):
        for category in (
            "keygen", "encaps", "encrypt", "decrypt",
            "derive_coins", "derive_key", "bch_encode",
        ):
            records.append(_record(
                "lifecycle", category, None, round_index, "key-0",
                f"key-0:lifecycle:{category}", sequence,
            ))
            sequence += 1
    if len(records) != 6768:
        raise RuntimeError("invalid synthetic release record count")
    return records


def _statistic() -> dict:
    return {
        "multiple_comparison": {"preregistered": True},
        "positive_control": {
            "synthetic": True,
            "included_in_measured_records": False,
            "offset_recovered": True,
        },
        "input_accounting": {
            "repeated_measurements_are_independent_inputs": False,
        },
    }


def _cycles(context: dict, manifests: dict, snapshot_files: dict) -> dict:
    records = _cycle_records()
    return {
        "schema": release_evidence.CYCLE_SCHEMA,
        "passed": True,
        "archive": {
            "path": "vcb-kem.pyz",
            "sha256": context["archive"]["sha256"],
        },
        "native": {
            alias: _metadata(module, context, manifests[module])
            for alias, module in release_evidence.ALIASES.items()
        },
        "loaded_binary_sha256_after": {
            alias: context["native"][module]["binary"]["sha256"]
            for alias, module in release_evidence.ALIASES.items()
        },
        "source_sha256": {
            path: snapshot_files[path]
            for path in sorted(release_evidence.timing_source_paths())
        },
        "parameters": {
            "iterations_per_bch_and_decaps_category": 128,
            "lifecycle_iterations_per_operation": 16,
            "permutations_per_comparison": 4000,
            "bootstrap_resamples_per_comparison": 2000,
            "corpus_key_count": 2,
            "corpus_messages_per_key": 1,
            "expected_records": 6768,
        },
        "fixtures": {
            "schema": common.RELEASE_CORPUS_SCHEMA,
            "corpus_id": "corpus-test",
            "key_count": 2,
            "message_count": 2,
        },
        "statistics": {
            "bch": {"ns": _statistic(), "cycles": _statistic()},
            "pke_fo": {"ns": _statistic(), "cycles": _statistic()},
        },
        "record_accounting": {
            "expected_records": 6768,
            "actual_records": 6768,
            "repeated_measurements_are_independent_inputs": False,
        },
        "counter": {
            "counter": {
                "units": "core_cycles",
                "tsc_substitute": False,
                "raw_unscaled": True,
            },
            "counter_state": "closed",
            "counter_closed": True,
            "affinity_restored": True,
            "actual_target_cpu": 0,
            "platform": {"machine": context["abi"]["machine"]},
            "validation": {
                "nondecreasing_observed": True,
                "successful_reads": 10000,
            },
        },
        "records": records,
    }


def _small_stack(context: dict) -> dict:
    passing = {
        "requested_stack_bytes": 65536,
        "configured_stack_bytes": 65536,
        "passed": True,
        "ok": True,
        "runner_completed": True,
        "stack_verified": True,
        "returncode": 0,
        "callback": {
            "entered": True,
            "scenario_returned": True,
            "result_queued": True,
            "exception": None,
        },
        "operations": sorted(release_evidence.STACK_OPERATIONS),
        "shared_key_sha256": "1" * 64,
        "fallback_sha256": "2" * 64,
        "thread_stack": {
            "low": 0,
            "high_exclusive": 65536,
            "reported_stack_bytes": 65536,
            "guard_bytes": 4096,
        },
        "loaded_binaries": [
            _loaded(module, context) for module in evidence.MODULES
        ],
    }
    return {
        "schema": release_evidence.SMALL_STACK_SCHEMA,
        "passed": True,
        "acceptance_scope": release_evidence.SMALL_STACK_SCOPE,
        "required_stack_bytes": 65536,
        "tool": context["tools"]["small_stack"],
        "archive": "vcb-kem.pyz",
        "archive_sha256": context["archive"]["sha256"],
        "consistent_shared_key_across_passing_sizes": True,
        "consistent_fallback_across_passing_sizes": True,
        "evaluations": [
            {"requested_stack_bytes": 53248, "passed": False},
            passing,
        ],
    }


def bind_semantic_reports(
    stage: Path,
    context: dict,
    build_only: bool = False,
) -> dict[str, dict]:
    checks = {
        name: evidence.bind_check({"passed": True}, context)
        for name in evidence.FUNCTIONAL_CHECKS
    }
    snapshot = build._report(
        stage / evidence.SOURCE_SNAPSHOT_PATH, context, source_snapshot=True
    )
    snapshot["path"] = evidence.SOURCE_SNAPSHOT_PATH
    checks["source_snapshot"] = snapshot
    if build_only:
        for name in evidence.REPORT_PATHS:
            checks[name] = evidence.bind_check(
                {"passed": False, "status": "not-run-build-only"}, context
            )
        return checks
    manifests = {
        module: json.loads((stage / f"{module}.json").read_text(encoding="utf-8"))
        for module in evidence.MODULES
    }
    snapshot_files = json.loads(
        (stage / evidence.SOURCE_SNAPSHOT_PATH).read_text(encoding="utf-8")
    )["files"]
    documents = {
        "native_audit": _native_audit(context, manifests),
        "cycle_measurements": _cycles(context, manifests, snapshot_files),
        "small_stack": _small_stack(context),
    }
    for name, document in documents.items():
        relative = evidence.REPORT_PATHS[name]
        path = stage / relative
        path.write_text(json.dumps(document, allow_nan=False), encoding="utf-8")
        evidence.bind_report(path, context)
        checks[name] = build._report(path, context)
        checks[name]["path"] = relative
    return checks


def make_candidate(root: Path, name: str):
    stage = root / name
    stage.mkdir()
    (stage / "vcb-kem.pyz").write_bytes(f"archive-{name}".encode())
    (stage / "launcher.py").write_bytes(release.LAUNCHER_SOURCE.encode("utf-8"))
    target = _native.runtime_target()
    for module in evidence.MODULES:
        filename = f"{module}{target['ext_suffix']}"
        binary = f"binary-{module}".encode()
        source = f"/* {module} test source */\n".encode()
        source_path = stage / "workspace" / "src" / "vcb_kem" / f"{module}.c"
        source_path.parent.mkdir(parents=True, exist_ok=True)
        source_path.write_bytes(source)
        (stage / filename).write_bytes(binary)
        (stage / f"{module}.json").write_text(json.dumps({
            "schema": "vcb-native-build-v1",
            "module": module,
            "target": target,
            "python_sha256": "a" * 64,
            "source": {
                "path": f"src/vcb_kem/{module}.c",
                "name": f"{module}.c",
                "sha256": evidence.sha256(source),
            },
            "binary": {
                "filename": filename,
                "sha256": evidence.sha256(binary),
            },
            "compiler": {"family": "test", "argv": ["test-compiler"]},
        }), encoding="utf-8")
    prepare_workspace(stage)
    context = build._source_snapshot(stage)
    checks = bind_semantic_reports(stage, context)
    return stage, checks, context


class ReleaseEvidenceSemanticTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)

    def tearDown(self):
        self.temporary.cleanup()

    def _rewrite(self, stage: Path, checks: dict, name: str, document: dict) -> None:
        path = stage / evidence.REPORT_PATHS[name]
        path.write_text(json.dumps(document, allow_nan=False), encoding="utf-8")
        checks[name]["sha256"] = evidence.sha256(path.read_bytes())

    def test_complete_semantic_reports_pass_manifest_and_reread(self):
        stage, checks, context = make_candidate(self.root, "valid")
        manifest = release.make_manifest(stage, checks, False)
        self.assertEqual(manifest["evidence_context"], context)
        self.assertEqual(release._validate_v2_candidate(stage, checks), context)

    def test_native_audit_semantic_tampering_is_rejected_with_consistent_hashes(self):
        stage, checks, context = make_candidate(self.root, "audit-bad")
        path = stage / evidence.REPORT_PATHS["native_audit"]
        original = json.loads(path.read_text(encoding="utf-8"))
        cases = (
            "source-violation", "machine-violation", "empty-sensitive",
            "empty-cleanup", "tool", "binary", "source-binding",
        )
        for case in cases:
            with self.subTest(case=case):
                document = copy.deepcopy(original)
                if case == "source-violation":
                    document["source_analysis"]["_bch_native"]["violations"] = [{"kind": "bad"}]
                elif case == "machine-violation":
                    document["machine_code"]["_bch_native"]["violations"] = [{"kind": "bad"}]
                elif case == "empty-sensitive":
                    document["source_analysis"]["_bch_native"]["functions"]["sensitive"]["secret_lines"] = []
                elif case == "empty-cleanup":
                    document["machine_code"]["_bch_native"]["secure_zero_evidence"] = []
                elif case == "tool":
                    document["tool"]["sha256"] = "0" * 64
                elif case == "binary":
                    document["artifacts"]["_bch_native"] = "0" * 64
                else:
                    document["source_analysis"]["_bch_native"]["sha256"] = "0" * 64
                self._rewrite(stage, checks, "native_audit", document)
                self.assertEqual(evidence.validate_candidate(stage, checks, False), context)
                with self.assertRaises(RuntimeError):
                    release.make_manifest(stage, checks, False)

    def test_cycle_semantic_tampering_is_rejected_with_consistent_hashes(self):
        stage, checks, context = make_candidate(self.root, "cycles-bad")
        path = stage / evidence.REPORT_PATHS["cycle_measurements"]
        original = json.loads(path.read_text(encoding="utf-8"))
        cases = (
            "records", "schema", "archive", "native", "source", "counter",
        )
        for case in cases:
            with self.subTest(case=case):
                document = copy.deepcopy(original)
                if case == "records":
                    document["records"].pop()
                elif case == "schema":
                    document["schema"] = "vcb-release-cpu-cycles-v1"
                elif case == "archive":
                    document["archive"]["sha256"] = "0" * 64
                elif case == "native":
                    document["native"]["bch"]["loaded_binary"]["sha256"] = "0" * 64
                elif case == "source":
                    document["source_sha256"]["analysis/release_timing.py"] = "0" * 64
                else:
                    document["counter"]["counter"]["tsc_substitute"] = True
                self._rewrite(stage, checks, "cycle_measurements", document)
                self.assertEqual(evidence.validate_candidate(stage, checks, False), context)
                with self.assertRaises(RuntimeError):
                    release.make_manifest(stage, checks, False)

    def test_small_stack_semantic_tampering_is_rejected_with_consistent_hashes(self):
        stage, checks, context = make_candidate(self.root, "stack-bad")
        path = stage / evidence.REPORT_PATHS["small_stack"]
        original = json.loads(path.read_text(encoding="utf-8"))
        cases = (
            "scope", "missing-52", "failed-64", "operations", "archive",
            "tool", "binary", "stack", "callback",
        )
        for case in cases:
            with self.subTest(case=case):
                document = copy.deepcopy(original)
                if case == "scope":
                    document["acceptance_scope"] = "other-scope"
                elif case == "missing-52":
                    document["evaluations"].pop(0)
                elif case == "failed-64":
                    document["evaluations"][1]["passed"] = False
                elif case == "operations":
                    document["evaluations"][1]["operations"].pop()
                elif case == "archive":
                    document["archive_sha256"] = "0" * 64
                elif case == "tool":
                    document["tool"]["sha256"] = "0" * 64
                elif case == "binary":
                    document["evaluations"][1]["loaded_binaries"][0]["sha256"] = "0" * 64
                elif case == "stack":
                    document["evaluations"][1]["stack_verified"] = False
                else:
                    document["evaluations"][1]["callback"]["scenario_returned"] = False
                self._rewrite(stage, checks, "small_stack", document)
                self.assertEqual(evidence.validate_candidate(stage, checks, False), context)
                with self.assertRaises(RuntimeError):
                    release.make_manifest(stage, checks, False)

    def test_publish_rereads_semantics_after_manifest_creation(self):
        stage, checks, context = make_candidate(self.root, "publish-bad")
        manifest = release.make_manifest(stage, checks, False)
        path = stage / evidence.REPORT_PATHS["small_stack"]
        document = json.loads(path.read_text(encoding="utf-8"))
        document["evaluations"][1]["operations"].pop()
        self._rewrite(stage, checks, "small_stack", document)
        manifest["files"][evidence.REPORT_PATHS["small_stack"]] = checks["small_stack"]["sha256"]
        self.assertEqual(evidence.validate_candidate(
            stage, manifest["checks"], False, expected_context=context
        ), context)
        with self.assertRaisesRegex(RuntimeError, "nine operations"):
            release.publish(stage, self.root / "output", manifest, False)


if __name__ == "__main__":
    unittest.main()
