"""Run unittest discovery and merge actual successes across supported platforms."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import sysconfig
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "analysis/results"
TARGETS = ("windows-msvc", "linux-gcc", "linux-clang")
REQUIRED = {
    "test_trusted_directory.LinuxTrustedDirectoryTests.test_" + method for method in (
        "create_verify_and_mode_tampering", "symlink_leaf_and_parent_are_rejected",
        "trusted_file_rejects_hard_links_and_group_write", "trusted_file_rejects_symlink",
    )
} | {
    "test_freethreaded.FreeThreadedIntegrationTests.test_cold_load_and_shared_inputs_without_gil_reenable",
    "test_native_audit.RealCompilerIntegrationTests.test_compiled_secret_and_public_divisions_are_distinguished",
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_native_table(module):
    """Exercise both public C entry points on the boundary at every position."""
    rho, message, coins, ciphertext = bytes(32), bytes(32), bytes(32), bytes(1576)
    # Encode two 3328s per triple, then increment just one of them to 3329.
    table = bytearray(b"\x00\x0d\xd0" * 43008)
    entries = (
        ("encrypt", lambda data: module.encrypt(data + rho, message, coins), 1576),
        ("decrypt", lambda data: module.decrypt(data, ciphertext), 32),
    )
    counts = {}
    for name, call, size in entries:
        for valid in (bytes(len(table)), bytes(table)):
            require(len(call(valid)) == size, f"{name} rejected in-range coefficients")
        rejected = 0
        for start in range(0, len(table), 3):
            for offset, inc in ((start, 1), (start + 1, 16)):
                table[offset] += inc
                try:
                    call(bytes(table))
                except ValueError as error:
                    require(str(error) == "public or secret polynomial coefficient is out of range",
                            f"{name} failed for an unrelated reason at coefficient {rejected}")
                    rejected += 1
                else:
                    raise RuntimeError(f"{name} accepted 3329 at coefficient {rejected}")
                finally:
                    table[offset] -= inc
        counts[name] = {"accepted_controls": 2, "single_rejections": rejected}
    return counts


def source_id():
    inputs = [p for folder in ("tests", "src", "scripts", "analysis", "formal")
              for p in (ROOT / folder).rglob("*")
              if ".lake" not in p.parts and p.suffix in {".c", ".py", ".lean", ".h"}]
    inputs += list((ROOT / "tests/vectors").glob("*.json"))
    inputs.append(ROOT / "analysis/real_sampler_inputs.txt")
    inputs += [RESULTS / n for n in ("real-sampler-crosscheck.json", "qrom-lean.json", "pke-core-semantics.json", "side-channel-contract.json",
                                      "pure-public-v5-contract.json", "pure-public-v5-functional.json",
                                      "pure-public-v5-path-contract.json")]
    data = {p.relative_to(ROOT).as_posix(): digest(p) for p in inputs}
    return hashlib.sha256(json.dumps(data, sort_keys=True).encode()).hexdigest()


class Results(unittest.TextTestResult):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.successes = set()

    def addSuccess(self, test):
        require(test.id() not in self.successes, "duplicate test identity")
        self.successes.add(test.id())
        super().addSuccess(test)


def version(name):
    return subprocess.check_output([name, "--version"], text=True).splitlines()[0]


def run(target, bin_dir):
    linux = target.startswith("linux-")
    compiler = target.split("-")[1]
    require(sys.platform == ("linux" if linux else "win32"), "wrong OS")
    require(bool(sysconfig.get_config_var("Py_GIL_DISABLED")) == linux
            and sys._is_gil_enabled() != linux and "PYTHON_GIL" not in os.environ,
            "unexpected interpreter or GIL override")
    env = {"target": target, "python": sys.version, "kernel": platform.release(),
           "machine": platform.machine(), "gil_enabled": sys._is_gil_enabled(),
           "built_without_gil": bool(sysconfig.get_config_var("Py_GIL_DISABLED")),
           "source_sha256": source_id(), "interpreter_sha256": digest(Path(sys.executable))}
    if linux:
        cc = shutil.which(compiler)
        require(cc and shutil.which("objdump"), "install the compiler and GNU binutils")
        Path(bin_dir, "cc").symlink_to(cc)
        os.environ["PATH"] = bin_dir + os.pathsep + os.environ["PATH"]
        os.environ["VCB_NATIVE_AUDIT_RUN_INTEGRATION"] = "1"
        require(Path(shutil.which("cc")).samefile(cc), "cc does not select the requested compiler")
        env.update(compiler=version("cc"), objdump=version("objdump"))
        env["distribution"] = platform.freedesktop_os_release()["PRETTY_NAME"]
    os.environ.update(PYTHONPATH=os.pathsep.join((str(ROOT / "src"), str(ROOT))),
                      PYTHONNOUSERSITE="1", PYTHONDONTWRITEBYTECODE="1")
    sys.path[:0] = [str(ROOT / "src"), str(ROOT)]
    from vcb_kem import bch, pke
    from vcb_kem._native import native_metadata
    from analysis import native_kernels
    env["binaries"] = {}
    env["native_kernels"] = {}
    for name, mod in (("bch", bch), ("pke", pke)):
        build = native_metadata(mod._native_module())
        require(build["compiler"]["family"] == compiler, "build native extensions with " + compiler)
        env["binaries"][name] = build["loaded_binary"]["sha256"]
        loaded = Path(build["loaded_binary"]["path"]).read_bytes()
        env["native_kernels"][name] = native_kernels.attest(loaded, compiler, name, env["binaries"][name])
        if target == "linux-gcc" and name == "pke":
            from analysis import amd64_validation
            env["amd64_validator"] = amd64_validation.attest(loaded, env["binaries"][name])
    env["native_table"] = check_native_table(pke._native_module())
    from analysis import v5_game_contract, v5_dynamic_contract, v5_sponge_contract, v5_c_ops, real_sampler_crosscheck
    proof = json.loads((RESULTS / "qrom-lean.json").read_bytes())
    real_sampler = v5_game_contract.sampler_evidence()
    real = real_sampler_crosscheck.run(target)
    require(real == real_sampler["targets"].get(target), "real SHAKE sampler mismatch")
    require(real["record_sha256"] == proof["v5_game_replay"].get("real_sampler_sha256"),
            "Lean and native sampler differ")
    env["real_sampler_sha256"] = real["record_sha256"]
    env["v5_game_replay_sha256"] = v5_game_contract.checked(proof, rerun=True)
    matrix = v5_dynamic_contract.witness(native=True)[2]
    require(matrix == proof["v5_game_replay"]["dynamic_matrix"], "dynamic matrix mismatch")
    env["dynamic_matrix_sha256"] = matrix["output_sha256"]
    fixed = v5_sponge_contract.prepare(v5_game_contract.fixture()[0], native=True)[2]
    require(fixed == proof["v5_game_replay"]["fixed_sponge"], "fixed sponge mismatch")
    env["fixed_sponge_sha256"] = fixed["output_sha256"]
    writes = v5_c_ops.witness(native=True)[2]
    require(writes == proof["v5_game_replay"]["lane_trace"], "C lane trace mismatch")
    env["lane_trace_sha256"] = writes["output_sha256"]
    from analysis import v5_key_codec
    env["key_codec"] = v5_key_codec.verify_compiled()
    env["byte_api_sha256"] = proof["v5_game_replay"]["byte_api"]["record_sha256"]
    suite = unittest.defaultTestLoader.discover("tests")
    result = unittest.TextTestRunner(verbosity=2, resultclass=Results).run(suite)
    skipped = {test.id(): reason for test, reason in result.skipped}
    require(result.wasSuccessful() and result.testsRun == len(result.successes) + len(skipped),
            "failures, duplicate cases or unaccounted results")
    require(not linux or REQUIRED <= result.successes, "missing Linux integration success")
    require(sys._is_gil_enabled() == env["gil_enabled"] and env["source_sha256"] == source_id(),
            "GIL state or source files changed during discovery")
    env["gil_enabled_after_tests"] = sys._is_gil_enabled()
    return dict(env, passed=sorted(result.successes), skipped=skipped)


def bind_game(reports, proof, outer, core):
    record = proof["v5_game_replay"]
    digest_value = hashlib.sha256(json.dumps(record, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    require(outer["games"]["replay_sha256"] == core["v5_game_replay_sha256"] == digest_value,
            "stale v0.5 game certificates")
    require(all(reports[t].get("v5_game_replay_sha256") == digest_value for t in TARGETS),
            "different v0.5 game replays")
    require(all(reports[t].get("dynamic_matrix_sha256") == record["dynamic_matrix"]["output_sha256"]
                for t in TARGETS), "different dynamic matrix outputs")
    require(outer["matrix_source"] == core["matrix_source"] and
            outer["games"]["dynamic_matrix"] == record["dynamic_matrix"], "stale matrix source")
    require(outer["keccak_round"] == core["keccak_round"], "inconsistent Keccak source match")
    require(outer["games"]["fixed_sponge"] == core["fixed_sponge"] == record["fixed_sponge"],
            "stale fixed sponge evidence")
    require(all(reports[t].get("fixed_sponge_sha256") == record["fixed_sponge"]["output_sha256"]
                for t in TARGETS), "different fixed sponge outputs")
    require(outer["games"]["lane_trace"] == core["lane_trace"] == record["lane_trace"],
            "stale lane trace")
    require(all(reports[t].get("lane_trace_sha256") == record["lane_trace"]["output_sha256"]
                for t in TARGETS), "different lane traces")
    real = outer["games"].get("real_sampler")
    require(isinstance(real, dict) and real == core.get("real_sampler"), "stale real sampler evidence")
    require(real.get("common_record_sha256") == record.get("real_sampler_sha256"),
            "Lean and native sampler differ")
    require(real.get("common_record_sha256") and
            all(reports[t].get("real_sampler_sha256") == real["common_record_sha256"]
                for t in TARGETS), "different real SHAKE sampler outputs")
    byte = record["byte_api"]
    require(outer["games"].get("byte_api") == core.get("byte_api") == byte,
            "stale byte API evidence")
    require(all(reports[t].get("byte_api_sha256") == byte["record_sha256"]
                for t in TARGETS), "different byte API outputs")
    codec = outer["games"].get("key_codec")
    require(isinstance(codec, dict) and core.get("key_codec") == codec and
            all(reports[t].get("key_codec") == codec for t in TARGETS),
            "different compiled key codecs")
    return digest_value


def bind_kernels(reports, proof, outer, core):
    from analysis import native_kernels
    base = native_kernels.contract()
    require(outer["security_obligations"].get("native_kernels") == core.get("native_kernels") == base,
            "inconsistent native kernel contracts")
    require(proof["formal_sha256"].get("V5Kernels.lean") == base["lean_sha256"]
            and proof["v5_game_replay"]["sources"].get("analysis/native_kernels.py") == base["checker_sha256"]
            and all(name in proof["checked_axioms"] for name in base["theorems"]),
            "unbound native kernel proof")
    for target in TARGETS:
        report = reports[target]
        compiler = target.split("-")[1]
        expected = {module: native_kernels.expected(compiler, module, report["binaries"][module])
                    for module in ("pke", "bch")}
        require(report.get("native_kernels") == expected, "loaded native kernels differ: " + target)


def bind_validator(reports, proof, outer, core):
    from analysis import amd64_validation
    base = amd64_validation.contract()
    require(outer["security_obligations"].get("amd64_validator") == core.get("amd64_validator") == base,
            "validator contracts differ")
    require(proof["formal_sha256"].get("V5AMD64.lean") == base["lean_sha256"] and
            proof["v5_game_replay"]["sources"].get("analysis/amd64_validation.py") == base["checker_sha256"]
            and all(name in proof["checked_axioms"] for name in base["theorems"]),
            "unbound validator proof")
    for target in TARGETS:
        require(reports[target].get("native_table") == {
            name: {"accepted_controls": 2, "single_rejections": 86016}
            for name in ("encrypt", "decrypt")
        }, "incomplete native table checks")
        if target != "linux-gcc":
            require("amd64_validator" not in reports[target], "validator assigned to a different target")
    report = reports["linux-gcc"]
    expected = dict(base, elf_sha256=report["binaries"]["pke"], symbol_address=0x1dc0, file_offset=0x1dc0)
    require(report.get("amd64_validator") == expected, "loaded GCC validator differs")


def combine(reports):
    require(set(reports) == set(TARGETS), "incomplete target matrix")
    require(len({r["source_sha256"] for r in reports.values()}) == 1, "different source revisions")
    universe = None
    passed = set()
    summary = {}
    for target, report in reports.items():
        successes = set(report["passed"])
        skipped = set(report["skipped"])
        require(report["target"] == target and not successes & skipped and len(successes) == len(report["passed"]),
                "inconsistent test identities")
        if target.startswith("linux-"):
            require(REQUIRED <= successes and report["gil_enabled"] is False, "incomplete Linux integration")
        if universe is None:
            universe = successes | skipped
        require(universe == successes | skipped, "different test inventories")
        passed.update(successes)
        summary[target] = dict(report, passed=len(successes), skipped_count=len(skipped))
    require(universe == passed, "uncovered tests: " + str(sorted(universe - passed)))
    return {"schema": "vcb-platform-coverage-v1", "discovered": len(universe),
            "passed_on_at_least_one_target": len(passed), "uncovered": [],
            "linux_required_passes": sorted(REQUIRED), "targets": summary, "test_ids": sorted(universe)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=(*TARGETS, "merge"))
    parser.add_argument("--directory", type=Path, default=ROOT / ".cache/platform")
    args = parser.parse_args()
    os.chdir(ROOT)
    args.directory.mkdir(parents=True, exist_ok=True)
    if args.action == "merge":
        inputs = {key: args.directory / f"{key}.json" for key in TARGETS}
        reports = {key: json.loads(path.read_bytes()) for key, path in inputs.items()}
        result = combine(reports)
        proof = json.loads((RESULTS / "qrom-lean.json").read_bytes())
        outer = json.loads((RESULTS / "pure-public-v5-contract.json").read_bytes())
        core = json.loads((RESULTS / "pke-core-semantics.json").read_bytes())
        result["v5_game_replay_sha256"] = bind_game(reports, proof, outer, core)
        bind_validator(reports, proof, outer, core)
        bind_kernels(reports, proof, outer, core)
        contract = json.loads((RESULTS / "side-channel-contract.json").read_bytes())
        v5_path = RESULTS / "pure-public-v5-path-contract.json"
        v5 = json.loads(v5_path.read_bytes())
        result["v5_path_contract_sha256"] = digest(v5_path)
        require(json.loads((RESULTS / "qrom-lean.json").read_bytes())["v5_path_contract_sha256"]
                == result["v5_path_contract_sha256"], "stale v0.5 proof")
        for key, path in inputs.items():
            require(reports[key]["source_sha256"] == source_id(), "stale matrix")
            require(reports[key]["binaries"] == contract["runs"][key]["pke"]["native_sha256"],
                    "timing and test binary digests differ")
            require(reports[key]["binaries"] == v5["runs"][key]["native_sha256"]
                    and reports[key]["interpreter_sha256"] == v5["runs"][key]["interpreter_sha256"],
                    "v0.5 measurement and test builds differ")
            result["targets"][key]["report_sha256"] = digest(path)
        output = RESULTS / "platform-coverage.json"
    else:
        with tempfile.TemporaryDirectory() as directory:
            result = run(args.action, directory)
        output = args.directory / f"{args.action}.json"
    output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(output)


if __name__ == "__main__":
    main()
