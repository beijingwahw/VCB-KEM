from __future__ import annotations

from pathlib import Path
import re
import sys

try:
    from . import evidence
except ImportError:
    import evidence

CYCLE_SCHEMA = "vcb-release-cpu-cycles-v2"
NATIVE_AUDIT_SCHEMA = "vcb-native-audit-v1"
SMALL_STACK_SCHEMA = "vcb-native-small-stack-v1"
SMALL_STACK_SCOPE = "original-52-64-kib-required-64"
STACK_SIZES = (53248, 65536)
STACK_OPERATIONS = frozenset({
    "bch_encode_decode_syndromes",
    "keygen",
    "encapsulate",
    "decrypt",
    "derive_key",
    "valid_decapsulate",
    "tampered_decapsulate",
    "implicit_reject_reference",
    "finish_reject",
})
ALIASES = {"bch": "_bch_native", "pke": "_pke_native"}


def _require(condition: object, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def _dict(value: object, description: str) -> dict[str, object]:
    _require(isinstance(value, dict), f"{description} must be an object")
    return value


def _list(value: object, description: str) -> list[object]:
    _require(isinstance(value, list), f"{description} must be a list")
    return value


def _valid_hash(value: object) -> bool:
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value) is not None


def _analysis_importable() -> None:
    root = str(Path(__file__).resolve().parent.parent)
    if root not in sys.path:
        sys.path.insert(0, root)


def timing_source_paths() -> frozenset[str]:
    _analysis_importable()
    from analysis import bch_native_timing, pke_native_timing

    return frozenset((*bch_native_timing.SOURCE_PATHS, *pke_native_timing.SOURCE_PATHS))


def _validate_timing_report(document: dict[str, object]) -> dict[str, object]:
    _analysis_importable()
    from analysis.release_timing import validate_report

    try:
        return validate_report(
            document,
            iterations=128,
            lifecycle_iterations=16,
            key_count=2,
            messages_per_key=1,
        )
    except RuntimeError:
        raise
    except (KeyError, TypeError, ValueError, IndexError) as error:
        raise RuntimeError(f"cycle report semantic validation failed: {error}") from error


def _bindings(
    stage: Path,
    context: dict[str, object],
) -> tuple[dict[str, dict[str, object]], dict[str, str]]:
    manifests = {}
    for module in evidence.MODULES:
        path = stage / context["native"][module]["manifest"]["path"]
        manifest, _ = evidence.read_json(path)
        manifests[module] = manifest
    snapshot, _ = evidence.read_json(stage / evidence.SOURCE_SNAPSHOT_PATH)
    files = _dict(snapshot.get("files"), "source snapshot files")
    return manifests, files


def _source_hash(
    module: str,
    manifest: dict[str, object],
    snapshot_files: dict[str, str],
) -> str:
    source = _dict(manifest.get("source"), f"{module} source")
    expected_path = f"src/vcb_kem/{module}.c"
    _require(
        source.get("path") == expected_path and source.get("name") == f"{module}.c",
        f"native source identity mismatch: {module}",
    )
    digest = source.get("sha256")
    _require(
        isinstance(digest, str) and snapshot_files.get(expected_path) == digest,
        f"native source is not bound by the candidate snapshot: {module}",
    )
    return digest


def _validate_loaded_binary(
    loaded: object,
    module: str,
    context: dict[str, object],
) -> None:
    loaded = _dict(loaded, f"{module} loaded binary")
    record = context["native"][module]
    _require(
        loaded.get("source") == "verified-per-user-copy"
        and loaded.get("sha256") == record["binary"]["sha256"],
        f"loaded native binary is not bound to the release: {module}",
    )
    loaded_path = loaded.get("path")
    _require(isinstance(loaded_path, str) and loaded_path, f"loaded native path is missing: {module}")
    path = Path(loaded_path)
    expected_directory = (
        f"{module}-{record['python_sha256'][:16]}-{record['binary']['sha256']}"
    )
    _require(
        path.name == record["binary"]["path"]
        and path.parent.name == expected_directory,
        f"loaded native path is not the bound protected copy: {module}",
    )


def _validate_native_metadata(
    metadata: object,
    module: str,
    context: dict[str, object],
    manifest: dict[str, object],
) -> None:
    metadata = _dict(metadata, f"{module} native metadata")
    record = context["native"][module]
    _require(
        metadata.get("module") == module
        and metadata.get("manifest_sha256") == record["manifest"]["sha256"]
        and metadata.get("target") == context["abi"]
        and metadata.get("python_sha256") == record["python_sha256"]
        and metadata.get("compiler") == context["toolchain"][module]
        and metadata.get("source") == manifest.get("source"),
        f"native metadata differs from the candidate context: {module}",
    )
    binary = _dict(metadata.get("binary"), f"{module} binary metadata")
    _require(
        binary.get("filename") == record["binary"]["path"]
        and binary.get("sha256") == record["binary"]["sha256"],
        f"native binary metadata differs from the candidate context: {module}",
    )
    _validate_loaded_binary(metadata.get("loaded_binary"), module, context)


def _empty_violations(document: dict[str, object], description: str) -> None:
    _require(document.get("passed") is True, f"{description} did not pass")
    _require(document.get("violations") == [], f"{description} contains violations")


def validate_native_audit(
    document: dict[str, object],
    context: dict[str, object],
    manifests: dict[str, dict[str, object]],
    snapshot_files: dict[str, str],
) -> None:
    _require(document.get("schema") == NATIVE_AUDIT_SCHEMA, "native audit requires its release report schema")
    _require(document.get("passed") is True and document.get("errors") == [], "native audit did not complete cleanly")
    _require(document.get("tool") == context["tools"]["native_audit"], "native audit tool binding differs")
    provenance = _dict(document.get("provenance"), "native audit provenance")
    _empty_violations(provenance, "native audit provenance")
    archive = _dict(provenance.get("archive"), "native audit archive")
    _require(archive.get("sha256") == context["archive"]["sha256"], "native audit archive binding differs")
    expected_artifacts = {
        module: context["native"][module]["binary"]["sha256"]
        for module in evidence.MODULES
    }
    _require(document.get("artifacts") == expected_artifacts, "native audit binary artifacts differ")
    metadata_documents = _dict(provenance.get("modules"), "native audit provenance modules")
    sources = _dict(document.get("source_analysis"), "native audit source analysis")
    machines = _dict(document.get("machine_code"), "native audit machine code")
    _require(
        set(metadata_documents) == set(sources) == set(machines) == set(evidence.MODULES),
        "native audit must cover exactly both native modules",
    )
    for module in evidence.MODULES:
        _validate_native_metadata(metadata_documents[module], module, context, manifests[module])
        expected_source = _source_hash(module, manifests[module], snapshot_files)
        source = _dict(sources[module], f"native source analysis: {module}")
        _empty_violations(source, f"native source analysis: {module}")
        _require(
            source.get("module") == module and source.get("sha256") == expected_source,
            f"native source analysis binding differs: {module}",
        )
        functions = _dict(source.get("functions"), f"native source functions: {module}")
        _require(functions, f"native source function coverage is empty: {module}")
        secret_lines = set()
        cleanup_lines = set()
        cleanup_calls = []
        for function in functions.values():
            function = _dict(function, f"native source function: {module}")
            secret_lines.update(_list(function.get("secret_lines"), f"secret lines: {module}"))
            cleanup_lines.update(_list(function.get("required_cleanup_lines"), f"cleanup lines: {module}"))
            cleanup_calls.extend(
                call for call in _list(function.get("secure_zero_calls"), f"cleanup calls: {module}")
                if isinstance(call, dict) and call.get("required") is True
            )
        _require(secret_lines, f"native sensitive source coverage is empty: {module}")
        _require(cleanup_lines and cleanup_calls, f"native source cleanup coverage is empty: {module}")
        for call in cleanup_calls:
            length = _dict(call.get("length_evidence"), f"native cleanup length: {module}")
            _require(
                call.get("complete") is True and length.get("passed") is True,
                f"native source cleanup proof is incomplete: {module}",
            )
        focused = _list(source.get("focused_checks"), f"native focused checks: {module}")
        _require(all(isinstance(item, dict) and item.get("passed") is True for item in focused), f"native focused source check failed: {module}")
        if module == "_pke_native":
            _require(focused, f"native focused source coverage is empty: {module}")

        machine = _dict(machines[module], f"native machine analysis: {module}")
        _empty_violations(machine, f"native machine analysis: {module}")
        machine_binary = _dict(machine.get("binary"), f"native machine binary: {module}")
        architecture = _dict(machine.get("architecture"), f"native machine architecture: {module}")
        _require(
            machine.get("module") == module
            and machine_binary.get("sha256") == expected_artifacts[module]
            and architecture.get("passed") is True,
            f"native machine binary or architecture binding differs: {module}",
        )
        machine_functions = _dict(machine.get("functions"), f"native machine functions: {module}")
        _require(machine_functions, f"native sensitive machine coverage is empty: {module}")
        for name, function in machine_functions.items():
            function = _dict(function, f"native machine function: {module}:{name}")
            source_lines = _list(function.get("source_lines"), f"machine source lines: {module}:{name}")
            necessary = _list(function.get("necessary_source_coverage"), f"machine necessary coverage: {module}:{name}")
            _require(
                type(function.get("instruction_count")) is int
                and function["instruction_count"] > 0
                and (source_lines or necessary),
                f"native sensitive machine function is unmapped: {module}:{name}",
            )
        line_map = _dict(machine.get("source_line_map"), f"native source line map: {module}")
        _require(line_map, f"native source line coverage is empty: {module}")
        zero = _list(machine.get("secure_zero_evidence"), f"native machine cleanup evidence: {module}")
        _require(zero, f"native machine cleanup coverage is empty: {module}")
        for item in zero:
            item = _dict(item, f"native machine cleanup proof: {module}")
            _require(
                item.get("passed") is True and item.get("source_cleanup_complete") is True,
                f"native machine cleanup proof failed: {module}",
            )
        zero_body = _dict(machine.get("secure_zero_body_evidence"), f"native zero body: {module}")
        zero_stores = _list(zero_body.get("zero_store_addresses"), f"native zero stores: {module}")
        _require(
            zero_body.get("passed") is True and zero_stores,
            f"native zero-body coverage is empty or unproven: {module}",
        )
        critical = _list(machine.get("critical_call_evidence"), f"native critical calls: {module}")
        if module == "_pke_native":
            _require(critical, "native critical-call coverage is empty: _pke_native")
        _require(
            all(isinstance(item, dict) and item.get("passed") is True for item in critical),
            f"native critical-call proof failed: {module}",
        )


def validate_cycle_measurements(
    document: dict[str, object],
    context: dict[str, object],
    manifests: dict[str, dict[str, object]],
    snapshot_files: dict[str, str],
) -> None:
    _require(document.get("schema") == CYCLE_SCHEMA, "cycle evidence requires vcb-release-cpu-cycles-v2")
    parameters = _dict(document.get("parameters"), "cycle measurement parameters")
    _require(
        type(parameters.get("iterations_per_bch_and_decaps_category")) is int
        and parameters["iterations_per_bch_and_decaps_category"] == 128
        and type(parameters.get("lifecycle_iterations_per_operation")) is int
        and parameters["lifecycle_iterations_per_operation"] == 16
        and type(parameters.get("permutations_per_comparison")) is int
        and parameters["permutations_per_comparison"] >= 4000
        and type(parameters.get("bootstrap_resamples_per_comparison")) is int
        and parameters["bootstrap_resamples_per_comparison"] >= 2000,
        "cycle evidence does not use the required release measurement contract",
    )
    _validate_timing_report(document)
    archive = _dict(document.get("archive"), "cycle archive")
    _require(archive.get("sha256") == context["archive"]["sha256"], "cycle archive binding differs")
    native = _dict(document.get("native"), "cycle native metadata")
    _require(set(native) == set(ALIASES), "cycle evidence must cover both native aliases")
    expected_after = {}
    for alias, module in ALIASES.items():
        metadata = native[alias]
        _validate_native_metadata(metadata, module, context, manifests[module])
        _source_hash(module, manifests[module], snapshot_files)
        expected_after[alias] = context["native"][module]["binary"]["sha256"]
    _require(document.get("loaded_binary_sha256_after") == expected_after, "cycle native binary changed during measurement")
    sources = _dict(document.get("source_sha256"), "cycle source bindings")
    _require(set(sources) == timing_source_paths(), "cycle analysis source coverage differs")
    for path, expected_hash in sources.items():
        _require(snapshot_files.get(path) == expected_hash, f"cycle source is not bound by the candidate snapshot: {path}")
    for tool in context["tools"].values():
        if tool["path"] in sources:
            _require(sources[tool["path"]] == tool["sha256"], f"cycle tool binding differs: {tool['path']}")
    _require(
        sources.get(context["tools"]["release_timing"]["path"]) == context["tools"]["release_timing"]["sha256"],
        "cycle release-timing tool binding is missing",
    )
    counter = _dict(document.get("counter"), "cycle counter metadata")
    counter_info = _dict(counter.get("counter"), "cycle counter implementation")
    validation = _dict(counter.get("validation"), "cycle counter validation")
    platform = _dict(counter.get("platform"), "cycle counter platform")
    _require(
        counter_info.get("units") == "core_cycles"
        and counter_info.get("tsc_substitute") is False
        and counter_info.get("raw_unscaled") is True
        and counter.get("counter_state") == "closed"
        and counter.get("counter_closed") is True
        and counter.get("affinity_restored") is True
        and validation.get("nondecreasing_observed") is True
        and type(validation.get("successful_reads")) is int
        and validation["successful_reads"] > 0
        and counter.get("actual_target_cpu") is not None
        and isinstance(platform.get("machine"), str)
        and platform["machine"].lower() == context["abi"]["machine"].lower(),
        "cycle evidence lacks a validated real target-CPU core-cycle counter",
    )


def _validate_stack_native(
    evaluation: dict[str, object],
    context: dict[str, object],
) -> None:
    loaded = _list(evaluation.get("loaded_binaries"), "small-stack loaded binaries")
    _require(len(loaded) == 2, "small-stack worker must load exactly both native modules")
    identified = set()
    for item in loaded:
        item = _dict(item, "small-stack loaded binary")
        matches = [
            module for module in evidence.MODULES
            if item.get("sha256") == context["native"][module]["binary"]["sha256"]
        ]
        _require(len(matches) == 1, "small-stack worker loaded an unbound binary")
        module = matches[0]
        _validate_loaded_binary(item, module, context)
        identified.add(module)
    _require(identified == set(evidence.MODULES), "small-stack native module coverage is incomplete")


def _validate_stack_evaluation(
    evaluation: dict[str, object],
    context: dict[str, object],
) -> None:
    requested = evaluation.get("requested_stack_bytes")
    _require(
        evaluation.get("passed") is True
        and evaluation.get("ok") is True
        and evaluation.get("runner_completed") is True
        and evaluation.get("stack_verified") is True
        and type(evaluation.get("returncode")) is int
        and evaluation["returncode"] == 0
        and evaluation.get("configured_stack_bytes") == requested,
        f"small-stack {requested}-byte scenario is not a completed OS-verified pass",
    )
    callback = _dict(evaluation.get("callback"), "small-stack callback")
    _require(
        callback.get("entered") is True
        and callback.get("scenario_returned") is True
        and callback.get("result_queued") is True
        and callback.get("exception") is None,
        f"small-stack {requested}-byte callback semantics are incomplete",
    )
    operations = _list(evaluation.get("operations"), "small-stack operations")
    _require(
        all(isinstance(operation, str) for operation in operations)
        and len(operations) == len(STACK_OPERATIONS)
        and set(operations) == STACK_OPERATIONS,
        f"small-stack {requested}-byte scenario does not cover all nine operations",
    )
    shared = evaluation.get("shared_key_sha256")
    fallback = evaluation.get("fallback_sha256")
    _require(
        _valid_hash(shared) and _valid_hash(fallback) and shared != fallback,
        f"small-stack {requested}-byte shared-key/fallback semantics are invalid",
    )
    stack = _dict(evaluation.get("thread_stack"), "small-stack thread stack")
    if "span_bytes" in stack:
        span = stack.get("span_bytes")
        _require(
            type(span) is int
            and requested - 4096 <= span <= ((requested + 65535) // 65536) * 65536,
            f"small-stack {requested}-byte Windows reservation is not OS-verified",
        )
    else:
        low = stack.get("low")
        high = stack.get("high_exclusive")
        size = stack.get("reported_stack_bytes")
        guard = stack.get("guard_bytes")
        _require(
            type(low) is int and low >= 0
            and type(high) is int and type(size) is int and size == requested
            and type(guard) is int and guard >= 0
            and high - low == size,
            f"small-stack {requested}-byte pthread bounds are not OS-verified",
        )
    _validate_stack_native(evaluation, context)


def validate_small_stack(
    document: dict[str, object],
    context: dict[str, object],
) -> None:
    _require(document.get("schema") == SMALL_STACK_SCHEMA, "small-stack evidence requires the original report schema")
    _require(document.get("passed") is True, "small-stack evidence did not pass")
    _require(
        document.get("acceptance_scope") == SMALL_STACK_SCOPE
        and document.get("required_stack_bytes") == 65536,
        "small-stack evidence does not use the original 52/64 KiB contract",
    )
    _require(document.get("tool") == context["tools"]["small_stack"], "small-stack tool binding differs")
    _require(document.get("archive_sha256") == context["archive"]["sha256"], "small-stack archive binding differs")
    evaluations = _list(document.get("evaluations"), "small-stack evaluations")
    _require(len(evaluations) == 2, "small-stack evidence must contain exactly the 52/64 KiB scenarios")
    evaluations = [_dict(item, "small-stack evaluation") for item in evaluations]
    _require(
        {item.get("requested_stack_bytes") for item in evaluations} == set(STACK_SIZES),
        "small-stack evidence does not contain exactly 53248 and 65536 bytes",
    )
    passing = [item for item in evaluations if item.get("passed") is True]
    for evaluation in passing:
        _validate_stack_evaluation(evaluation, context)
    required = [item for item in passing if item.get("requested_stack_bytes") == 65536]
    _require(len(required) == 1, "small-stack evidence lacks the mandatory passing 64 KiB scenario")
    shared = {item["shared_key_sha256"] for item in passing}
    fallback = {item["fallback_sha256"] for item in passing}
    _require(
        len(shared) == 1 and len(fallback) == 1
        and document.get("consistent_shared_key_across_passing_sizes") is True
        and document.get("consistent_fallback_across_passing_sizes") is True,
        "small-stack shared-key/fallback results are inconsistent",
    )


def validate_candidate_reports(stage: Path, context: dict[str, object]) -> None:
    evidence.validate_context(context)
    manifests, snapshot_files = _bindings(stage, context)
    audit, _ = evidence.validate_report(stage / evidence.REPORT_PATHS["native_audit"], context)
    cycles, _ = evidence.validate_report(stage / evidence.REPORT_PATHS["cycle_measurements"], context)
    stack, _ = evidence.validate_report(stage / evidence.REPORT_PATHS["small_stack"], context)
    validate_native_audit(audit, context, manifests, snapshot_files)
    validate_cycle_measurements(cycles, context, manifests, snapshot_files)
    validate_small_stack(stack, context)
