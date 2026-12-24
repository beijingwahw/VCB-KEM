import contextlib
import hashlib
import os
import sys
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock

from scripts import linux_baseline as baseline


DIGEST = "sha256:" + "a" * 64
OTHER_DIGEST = "sha256:" + "b" * 64
PYTHON_METADATA = {
    "build_config": {
        "CC": "gcc",
        "CFLAGS": "-test",
        "CONFIG_ARGS": "--prefix=/usr/local",
        "LDFLAGS": "",
        "Py_ENABLE_SHARED": 0,
        "SOABI": "cpython-314-x86_64-linux-gnu",
        "prefix": "/usr/local",
    },
    "implementation": "CPython",
    "gil_disabled": False,
    "libc": ["glibc", "2.36"],
    "machine": "x86_64",
    "platform": "Linux-test",
    "python_build": ["main", "test"],
    "python_executable": "/usr/local/bin/python",
    "python_version": "3.14.0",
    "release": "test",
    "system": "Linux",
    "version": "3.14.0 (test)",
    "version_info": [3, 14, 0],
}
SOURCE_PYTHON_METADATA = dict(
    PYTHON_METADATA,
    build_config=dict(
        PYTHON_METADATA["build_config"],
        CONFIG_ARGS="--prefix=/opt/python --enable-shared --with-ensurepip=no",
        Py_ENABLE_SHARED=1,
        prefix="/opt/python",
    ),
    python_executable="/opt/python/bin/python",
    python_version="3.14.8",
    version="3.14.8 (test)",
    version_info=[3, 14, 8],
)


class LinuxBindMountTests(unittest.TestCase):
    def test_owner_matches_output_reader_in_build_and_diagnostics(self):
        from scripts import linux_diagnostics

        with (mock.patch.object(sys, "platform", "linux"),
              mock.patch.object(os, "geteuid", return_value=1001, create=True),
              mock.patch.object(os, "getegid", return_value=120, create=True)):
            for command in (baseline.container_build_arguments("gcc", Path.cwd()),
                            linux_diagnostics.diagnostic_docker_arguments(
                                "image", Path.cwd(), Path.cwd(), ["python", "-V"])):
                self.assertEqual(command.count("--user"), 1)
                self.assertEqual(command[command.index("--user") + 1], "1001:120")
                self.assertLess(command.index("--user"), command.index("--workdir"))
                self.assertEqual(command[command.index("--network") + 1], "none")
        with mock.patch.object(sys, "platform", "win32"):
            self.assertEqual(baseline.bind_output_user(), [])


class FakeRunner:
    def __init__(
        self,
        output_root,
        fail_names=(),
        source_base_id=baseline.SOURCE_BASE_IMAGE_ID,
        architecture="amd64",
        machine="x86_64",
        base_image=baseline.BASE_IMAGE,
        empty_platform_fields=False,
        registry_platform=None,
        source_base_image=baseline.SOURCE_BASE_IMAGE,
        source_base_repo_digest=None,
    ):
        self.output_root = output_root
        self.fail_names = set(fail_names)
        self.source_base_id = source_base_id
        self.architecture = architecture
        self.machine = machine
        self.base_image = base_image
        self.empty_platform_fields = empty_platform_fields
        self.registry_platform = registry_platform
        self.source_base_image = source_base_image
        self.source_base_repo_digest = source_base_repo_digest
        self.calls = []

    def run(self, name, argv):
        command = list(argv)
        self.calls.append((name, command))
        if name in self.fail_names:
            raise baseline.BaselineError(f"injected failure: {name}")
        if name == "estimator-clone":
            Path(command[-1]).mkdir(parents=True)
            return ""
        if name == "source-base-pull":
            return f"Digest: {self.source_base_repo_digest}\nStatus: Downloaded\n"
        if name == "docker-pull":
            return f"Digest: {DIGEST}\nStatus: Downloaded\n"
        if name == "base-image-inspect":
            if command[-1] in {
                baseline.SOURCE_BASE_IMAGE,
                f"{self.source_base_image}@{self.source_base_repo_digest}",
            }:
                repo_digests = (
                    []
                    if self.source_base_image == baseline.SOURCE_BASE_IMAGE
                    else [
                        f"{self.source_base_image.rsplit(':', 1)[0]}@{self.source_base_repo_digest}"
                    ]
                )
                return json.dumps(
                    [
                        {
                            "Id": self.source_base_id,
                            "RepoDigests": repo_digests,
                            "RepoTags": [self.source_base_image],
                            "Os": "linux",
                            "Architecture": "amd64",
                        }
                    ]
                )
            return json.dumps(
                [
                    {
                        "Id": "sha256:base-image-id",
                        "RepoDigests": [f"{self.base_image.rsplit(':', 1)[0]}@{DIGEST}"],
                        "RepoTags": [self.base_image],
                        "Os": "" if self.empty_platform_fields else "linux",
                        "Architecture": "" if self.empty_platform_fields else self.architecture,
                    }
                ]
            )
        if name == "base-registry-manifest":
            platform = self.registry_platform or self.architecture
            variant = "/v8" if platform == "arm64" else ""
            return f"Digest: {DIGEST}\n  Platform: linux/{platform}{variant}\n"
        if name == "toolchain-image-inspect":
            source = command[-1].startswith((
                baseline.SOURCE_TOOLCHAIN_IMAGE,
                baseline.SOURCE_FREE_TOOLCHAIN_IMAGE,
            ))
            return json.dumps(
                [
                    {
                        "Id": (
                            "sha256:source-toolchain-image-id"
                            if source
                            else "sha256:toolchain-image-id"
                        ),
                        "RepoDigests": [],
                        "RepoTags": [command[-1]],
                        "Os": "" if self.empty_platform_fields else "linux",
                        "Architecture": "" if self.empty_platform_fields else self.architecture,
                    }
                ]
            )
        if name == "toolchain-python-platform":
            if any(item.startswith(baseline.SOURCE_FREE_TOOLCHAIN_IMAGE) for item in command):
                metadata = dict(
                    SOURCE_PYTHON_METADATA,
                    gil_disabled=True,
                    build_config=dict(
                        SOURCE_PYTHON_METADATA["build_config"],
                        CONFIG_ARGS=(
                            SOURCE_PYTHON_METADATA["build_config"]["CONFIG_ARGS"]
                            + " --disable-gil"
                        ),
                    ),
                )
            elif any(item.startswith(baseline.SOURCE_TOOLCHAIN_IMAGE) for item in command):
                metadata = SOURCE_PYTHON_METADATA
            else:
                metadata = dict(PYTHON_METADATA, machine=self.machine)
            return json.dumps(metadata) + "\n"
        if name == "base-python-platform":
            return json.dumps(dict(PYTHON_METADATA, machine=self.machine)) + "\n"
        if name in {"gcc-version", "clang-version"}:
            return f"{name} test version\n"
        if name in {"build-gcc", "build-clang"}:
            compiler = name.removeprefix("build-")
            summary = {"status": "passed", "compiler": compiler}
            build_root = self.output_root / compiler
            (build_root / "build-summary.json").write_text(
                json.dumps(summary), encoding="utf-8"
            )
            return json.dumps(summary) + "\n"
        return ""


class LinuxBaselineTests(unittest.TestCase):
    def test_real_digest_is_required_and_must_match_pull(self):
        inspect = {"RepoDigests": [f"python@{DIGEST}"]}
        self.assertEqual(
            baseline.resolve_repo_digest(inspect, f"Digest: {DIGEST}\n"),
            (f"python@{DIGEST}", DIGEST),
        )
        with self.assertRaises(baseline.BaselineError):
            baseline.resolve_repo_digest({"RepoDigests": []})
        with self.assertRaises(baseline.BaselineError):
            baseline.resolve_repo_digest(inspect, f"Digest: {OTHER_DIGEST}\n")

    def test_python_version_cannot_be_downgraded(self):
        invalid = dict(PYTHON_METADATA, version_info=[3, 12, 0])
        with self.assertRaises(baseline.BaselineError):
            baseline.validate_python(invalid, "test image")

    def test_gcc_clang_matrix_uses_pinned_image_and_isolated_mounts(self):
        with tempfile.TemporaryDirectory() as directory:
            output_root = Path(directory)
            runner = FakeRunner(output_root)
            with contextlib.redirect_stdout(io.StringIO()):
                result = baseline.run_baseline(runner, skip_docker_pull=False)

            self.assertEqual(
                [name for name, _ in runner.calls],
                [
                    "docker-pull",
                    "base-image-inspect",
                    "base-python-platform",
                    "toolchain-build",
                    "toolchain-image-inspect",
                    "toolchain-python-platform",
                    "gcc-version",
                    "clang-version",
                    "build-gcc",
                    "build-clang",
                ],
            )
            calls = dict(runner.calls)
            build_command = calls["toolchain-build"]
            build_arg = build_command[build_command.index("--build-arg") + 1]
            self.assertEqual(build_arg, f"BASE_IMAGE={baseline.BASE_IMAGE}@{DIGEST}")
            self.assertEqual(result["base_image"]["id"], "sha256:base-image-id")
            self.assertEqual(
                result["toolchain_image"]["id"], "sha256:toolchain-image-id"
            )

            for compiler in baseline.COMPILERS:
                with self.subTest(compiler=compiler):
                    command = calls[f"build-{compiler}"]
                    self.assertEqual(command[:2], ["docker", "run"])
                    self.assertEqual(
                        command[command.index("--network") + 1], "none"
                    )
                    mounts = [
                        command[index + 1]
                        for index, value in enumerate(command[:-1])
                        if value == "--mount"
                    ]
                    self.assertEqual(
                        mounts,
                        [
                            f"type=bind,source={baseline.ROOT},target=/work,readonly",
                            f"type=bind,source={output_root},target=/out",
                            f"type=bind,source={baseline.ROOT / '.cache' / 'lattice-estimator'},target=/work/.cache/lattice-estimator,readonly",
                        ],
                    )
                    self.assertEqual(
                        command[-8:],
                        [
                            baseline.TOOLCHAIN_IMAGE,
                            "python",
                            "/work/scripts/build.py",
                            "--output-root",
                            f"/out/{compiler}",
                            "--compiler",
                            compiler,
                            "--build-only",
                        ],
                    )
                    for variable in (
                        "PYTHONDONTWRITEBYTECODE=1",
                        "HOME=/tmp",
                        f"CC={compiler}",
                        "GIT_CONFIG_COUNT=2",
                        "GIT_CONFIG_KEY_0=safe.directory",
                        "GIT_CONFIG_VALUE_0=/work",
                        "GIT_CONFIG_KEY_1=safe.directory",
                        "GIT_CONFIG_VALUE_1=/work/.cache/lattice-estimator",
                    ):
                        self.assertIn(variable, command)
                    self.assertEqual(
                        [flag for flag in command if flag.startswith("CFLAGS=")],
                        ["CFLAGS=-fno-crossjumping"] if compiler == "gcc" else
                        ["CFLAGS=-fno-unroll-loops -mllvm -enable-tail-merge=false -momit-leaf-frame-pointer"],
                    )
                    self.assertNotIn("git", command)
                    self.assertEqual(
                        result["builds"][baseline.COMPILERS.index(compiler)][
                            "build_summary"
                        ]["selected"]["data"]["compiler"],
                        compiler,
                    )

    def test_arm64_mirror_digest_platform_and_runtime_are_bound(self):
        mirror = "public.ecr.aws/docker/library/python:3.14-bookworm"
        with tempfile.TemporaryDirectory() as directory:
            runner = FakeRunner(
                Path(directory),
                architecture="arm64",
                machine="aarch64",
                base_image=mirror,
            )
            with contextlib.redirect_stdout(io.StringIO()):
                result = baseline.run_baseline(
                    runner,
                    skip_docker_pull=False,
                    base_image=mirror,
                    platform="linux/arm64",
                )
            calls = dict(runner.calls)
            self.assertEqual(
                calls["docker-pull"],
                ["docker", "pull", "--platform=linux/arm64", mirror],
            )
            self.assertNotIn("base-registry-manifest", calls)
            build_command = calls["toolchain-build"]
            self.assertIn("--platform=linux/arm64", build_command)
            self.assertEqual(
                build_command[build_command.index("--build-arg") + 1],
                f"BASE_IMAGE={mirror}@{DIGEST}",
            )
            self.assertEqual(result["base_image"]["requested_platform"], "linux/arm64")
            self.assertEqual(result["base_image"]["platform_evidence"], "docker-image-inspect")
            self.assertFalse(result["base_image"]["official_python_docker_image"])
            self.assertEqual(result["base_image"]["python"]["machine"], "aarch64")
            self.assertEqual(result["toolchain_image"]["requested_platform"], "linux/arm64")
            self.assertEqual(result["toolchain_image"]["reference"], f"{baseline.TOOLCHAIN_IMAGE}-arm64")
            for name in (
                "base-python-platform",
                "toolchain-python-platform",
                "gcc-version",
                "clang-version",
                "build-gcc",
                "build-clang",
            ):
                self.assertIn("--platform=linux/arm64", calls[name])

    def test_missing_image_fields_require_registry_and_runtime_evidence(self):
        mirror = "public.ecr.aws/docker/library/python:3.14-bookworm"
        with tempfile.TemporaryDirectory() as directory:
            runner = FakeRunner(
                Path(directory),
                architecture="",
                machine="aarch64",
                base_image=mirror,
                empty_platform_fields=True,
                registry_platform="arm64",
            )
            with contextlib.redirect_stdout(io.StringIO()):
                result = baseline.run_baseline(
                    runner,
                    skip_docker_pull=False,
                    base_image=mirror,
                    platform="linux/arm64",
                )
            names = [name for name, _ in runner.calls]
            self.assertIn("base-registry-manifest", names)
            self.assertLess(
                names.index("base-registry-manifest"),
                names.index("base-python-platform"),
            )
            self.assertEqual(
                result["base_image"]["platform_evidence"],
                "registry-manifest-and-python-machine",
            )
            self.assertEqual(result["toolchain_image"]["platform_evidence"], "python-machine")

    def test_incompatible_platform_and_source_options_fail_before_docker(self):
        with tempfile.TemporaryDirectory() as directory:
            runner = FakeRunner(Path(directory))
            with self.assertRaises(baseline.BaselineError):
                baseline.run_baseline(runner, False, platform="linux/ppc64le")
            self.assertEqual(runner.calls, [])
        mirror = "public.ecr.aws/docker/library/python:3.14-bookworm"
        for extra in (["--base-image", mirror], ["--platform", "linux/arm64"]):
            with self.subTest(extra=extra), contextlib.redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit):
                    baseline.parse_arguments([
                        "--output-root",
                        "out",
                        "--source-tarball",
                        "source.tgz",
                        "--source-sha256",
                        "0" * 64,
                        *extra,
                    ])

    def test_source_mode_uses_tar_context_and_validates_local_toolchain(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source_root = root / "source"
            source_root.mkdir()
            output_root = root / "output"
            tarball = source_root / "Python-3.14.8.tgz"
            payload = b"mock CPython source tarball"
            tarball.write_bytes(payload)
            source_sha256 = hashlib.sha256(payload).hexdigest()
            runner = FakeRunner(output_root)
            with contextlib.redirect_stdout(io.StringIO()):
                result = baseline.run_baseline(
                    runner,
                    skip_docker_pull=False,
                    source_tarball=tarball,
                    source_sha256=source_sha256,
                )

            self.assertEqual(
                [name for name, _ in runner.calls],
                [
                    "base-image-inspect",
                    "toolchain-build",
                    "toolchain-image-inspect",
                    "toolchain-python-platform",
                    "gcc-version",
                    "clang-version",
                    "build-gcc",
                    "build-clang",
                ],
            )
            calls = dict(runner.calls)
            build_command = calls["toolchain-build"]
            self.assertIn("--pull=false", build_command)
            self.assertEqual(build_command[-1], str(source_root))
            self.assertTrue(
                build_command[build_command.index("--file") + 1].endswith(
                    "linux-314-source.Dockerfile"
                )
            )
            build_args = [
                build_command[index + 1]
                for index, value in enumerate(build_command[:-1])
                if value == "--build-arg"
            ]
            self.assertEqual(
                build_args,
                [
                    f"BASE_IMAGE={baseline.SOURCE_BASE_IMAGE}",
                    "SOURCE_TARBALL=Python-3.14.8.tgz",
                    f"SOURCE_SHA256={source_sha256}",
                    f"SOURCE_URL={baseline.SOURCE_URL}",
                ],
            )
            for name, command in runner.calls:
                if command[:2] == ["docker", "run"]:
                    with self.subTest(command=name):
                        self.assertIn("--pull=never", command)
            for compiler in baseline.COMPILERS:
                command = calls[f"build-{compiler}"]
                self.assertEqual(command[-8], baseline.SOURCE_TOOLCHAIN_IMAGE)
                self.assertIn("GIT_CONFIG_COUNT=2", command)
                self.assertIn(
                    "GIT_CONFIG_VALUE_1=/work/.cache/lattice-estimator", command
                )
                build = result["builds"][baseline.COMPILERS.index(compiler)]
                self.assertEqual(
                    build["build_summary"]["selected"]["source"],
                    f"{compiler}/build-summary.json",
                )
            self.assertEqual(result["base_image"]["id"], baseline.SOURCE_BASE_IMAGE_ID)
            self.assertFalse(result["base_image"]["official_python_docker_image"])
            self.assertEqual(
                result["toolchain_image"]["python_build_config"]["prefix"],
                "/opt/python",
            )
            fallback = result["source_fallback"]
            self.assertEqual(fallback["sha256"], source_sha256)
            self.assertEqual(fallback["tarball_bytes"], len(payload))
            self.assertEqual(fallback["build_context"], str(source_root))
            self.assertEqual(fallback["signature_verification"], "not_performed")
            self.assertFalse(fallback["official_python_docker_image"])

    def test_alternate_source_base_is_pinned_and_keeps_toolchain_images_distinct(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            tarball = root / "Python-3.14.8.tgz"
            payload = b"mock CPython source tarball"
            tarball.write_bytes(payload)
            source_sha256 = hashlib.sha256(payload).hexdigest()
            source_base = "public.ecr.aws/docker/library/debian:trixie"
            digest = "sha256:" + "d" * 64
            runner = FakeRunner(
                root / "output",
                source_base_id="sha256:debian-source-base-id",
                source_base_image=source_base,
                source_base_repo_digest=digest,
            )
            with contextlib.redirect_stdout(io.StringIO()):
                result = baseline.run_baseline(
                    runner,
                    skip_docker_pull=False,
                    source_tarball=tarball,
                    source_sha256=source_sha256,
                    free_threaded=True,
                    source_base_image=source_base,
                    source_base_digest=digest,
                )
            expected_image = baseline.source_toolchain_image_name(
                source_base, digest, True
            )
            self.assertTrue(expected_image.endswith(digest[-16:]))
            self.assertNotEqual(expected_image, baseline.SOURCE_FREE_TOOLCHAIN_IMAGE)
            calls = dict(runner.calls)
            self.assertEqual(
                calls["source-base-pull"], ["docker", "pull", f"{source_base}@{digest}"]
            )
            self.assertEqual(
                calls["base-image-inspect"][-1], f"{source_base}@{digest}"
            )
            build_command = calls["toolchain-build"]
            build_args = [
                build_command[index + 1]
                for index, value in enumerate(build_command[:-1])
                if value == "--build-arg"
            ]
            self.assertEqual(build_args[0], f"BASE_IMAGE={source_base}@{digest}")
            self.assertIn("PYTHON_CONFIGURE_FLAGS=--disable-gil", build_args)
            self.assertEqual(build_command[build_command.index("--tag") + 1], expected_image)
            self.assertEqual(result["base_image"]["id"], "sha256:debian-source-base-id")
            self.assertEqual(
                result["base_image"]["repo_digest"],
                f"{source_base.rsplit(':', 1)[0]}@{digest}",
            )
            self.assertEqual(result["base_image"]["pinned_reference"], f"{source_base}@{digest}")
            self.assertTrue(result["base_image"]["pulled_by_digest"])
            self.assertEqual(
                result["base_image"]["image_source"],
                "explicit-alternate-registry-not-independent-authenticity-proof",
            )
            self.assertEqual(result["toolchain_image"]["reference"], expected_image)
            self.assertIs(result["toolchain_image"]["python"]["gil_disabled"], True)
            for compiler in baseline.COMPILERS:
                self.assertEqual(calls[f"build-{compiler}"][-8], expected_image)

    def test_alternate_source_base_rejects_bad_options_and_digest_mismatch(self):
        source_base = "public.ecr.aws/docker/library/debian:trixie"
        common = [
            "--output-root",
            "out",
            "--source-tarball",
            "source.tgz",
            "--source-sha256",
            "0" * 64,
        ]
        cases = (
            ["--source-base-image", source_base],
            ["--source-base-image", source_base, "--source-base-digest", DIGEST, "--skip-docker-pull"],
            ["--source-base-digest", DIGEST],
        )
        for extra in cases:
            with self.subTest(options=extra), contextlib.redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit):
                    baseline.parse_arguments([*common, *extra])
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            tarball = root / "Python-3.14.8.tgz"
            payload = b"mock CPython source tarball"
            tarball.write_bytes(payload)
            source_sha256 = hashlib.sha256(payload).hexdigest()
            for case in ("skip-pull", "bad-digest", "missing-source"):
                with self.subTest(case=case):
                    runner = FakeRunner(
                        root / "output",
                        source_base_image=source_base,
                        source_base_repo_digest=DIGEST,
                    )
                    with self.assertRaises(baseline.BaselineError):
                        if case == "missing-source":
                            baseline.run_baseline(
                                runner,
                                False,
                                source_base_image=source_base,
                                source_base_digest=DIGEST,
                            )
                        else:
                            baseline.run_baseline(
                                runner,
                                case == "skip-pull",
                                source_tarball=tarball,
                                source_sha256=source_sha256,
                                source_base_image=source_base,
                                source_base_digest="sha256:bad" if case == "bad-digest" else DIGEST,
                            )
                    self.assertEqual(runner.calls, [])
            runner = FakeRunner(
                root / "output",
                source_base_image=source_base,
                source_base_repo_digest=DIGEST,
            )
            with self.assertRaises(baseline.BaselineError):
                baseline.run_baseline(
                    runner,
                    False,
                    source_tarball=tarball,
                    source_sha256=source_sha256,
                    source_base_image=source_base,
                    source_base_digest=OTHER_DIGEST,
                )
            self.assertEqual(
                [name for name, _ in runner.calls],
                ["source-base-pull", "base-image-inspect"],
            )

    def test_free_threaded_source_mode_uses_distinct_image_and_explicit_gil_validation(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            tarball = root / "Python-3.14.8.tgz"
            payload = b"mock CPython source tarball"
            tarball.write_bytes(payload)
            source_sha256 = hashlib.sha256(payload).hexdigest()
            runner = FakeRunner(root / "output")
            with contextlib.redirect_stdout(io.StringIO()):
                result = baseline.run_baseline(
                    runner,
                    skip_docker_pull=False,
                    source_tarball=tarball,
                    source_sha256=source_sha256,
                    free_threaded=True,
                )
            build_command = dict(runner.calls)["toolchain-build"]
            build_args = [
                build_command[index + 1]
                for index, value in enumerate(build_command[:-1])
                if value == "--build-arg"
            ]
            self.assertIn("PYTHON_CONFIGURE_FLAGS=--disable-gil", build_args)
            self.assertEqual(
                build_command[build_command.index("--tag") + 1],
                baseline.SOURCE_FREE_TOOLCHAIN_IMAGE,
            )
            self.assertEqual(
                result["source_fallback"]["configure_flags"], "--disable-gil"
            )
            self.assertIs(result["toolchain_image"]["python"]["gil_disabled"], True)
            for compiler in baseline.COMPILERS:
                command = dict(runner.calls)[f"build-{compiler}"]
                self.assertEqual(command[-8], baseline.SOURCE_FREE_TOOLCHAIN_IMAGE)

    def test_requested_gil_configuration_is_explicit_and_never_inferred(self):
        for expected, actual in ((True, False), (False, True), (True, None)):
            with self.subTest(expected=expected, actual=actual):
                metadata = dict(SOURCE_PYTHON_METADATA, gil_disabled=actual)
                with self.assertRaisesRegex(baseline.BaselineError, "GIL configuration"):
                    baseline.validate_source_python(
                        metadata, "source test", expected_gil_disabled=expected
                    )
        self.assertIs(
            baseline.validate_source_python(
                SOURCE_PYTHON_METADATA, "source test", expected_gil_disabled=False
            )["gil_disabled"],
            False,
        )
        self.assertEqual(
            baseline.validate_source_python(SOURCE_PYTHON_METADATA, "source test"),
            SOURCE_PYTHON_METADATA,
        )

    def test_free_threaded_requires_explicit_source_mode_and_records_cli_scope(self):
        with contextlib.redirect_stderr(io.StringIO()):
            with self.assertRaises(SystemExit):
                baseline.parse_arguments(["--output-root", "out", "--free-threaded"])
        source_base = "public.ecr.aws/docker/library/debian:trixie"
        with tempfile.TemporaryDirectory() as directory:
            output_root = Path(directory) / "baseline"
            with mock.patch.object(baseline, "run_baseline", return_value={}) as run:
                returncode = baseline.main([
                    "--output-root",
                    str(output_root),
                    "--source-tarball",
                    "Python-3.14.8.tgz",
                    "--source-sha256",
                    "0" * 64,
                    "--free-threaded",
                    "--source-base-image",
                    source_base,
                    "--source-base-digest",
                    DIGEST,
                ])
            self.assertEqual(returncode, 0)
            self.assertTrue(run.call_args.kwargs["free_threaded"])
            self.assertEqual(run.call_args.kwargs["source_base_image"], source_base)
            self.assertEqual(run.call_args.kwargs["source_base_digest"], DIGEST)
            summary = json.loads((output_root / "summary.json").read_text(encoding="utf-8"))
            self.assertEqual(summary["mode"], "cpython-source-free-threaded")
            self.assertTrue(summary["scope"]["free_threaded"])
            self.assertEqual(summary["scope"]["configure_flags"], "--disable-gil")

    def test_direct_script_imports_project_analysis_without_pythonpath(self):
        code = (
            "import sys;"
            f"sys.path.insert(0, {str(baseline.ROOT / 'scripts')!r});"
            "import linux_baseline as baseline;"
            "print(baseline._estimator_record(baseline.ROOT / '.cache' / 'lattice-estimator')['commit'])"
        )
        environment = dict(os.environ)
        environment.pop("PYTHONPATH", None)
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        with tempfile.TemporaryDirectory() as directory:
            result = subprocess.run(
                [sys.executable, "-c", code],
                cwd=directory,
                env=environment,
                capture_output=True,
                text=True,
            )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(
            result.stdout.strip(),
            "f31b86fe490ab11abb4a69efa13007583791e10a",
        )

    def test_missing_estimator_is_pinned_and_mounted_without_overwriting_existing_worktrees(self):
        with tempfile.TemporaryDirectory() as directory:
            checkout = Path(directory) / "checkout"
            runner = FakeRunner(Path(directory) / "output")
            with (
                mock.patch.object(baseline, "ROOT", checkout),
                mock.patch.object(baseline, "_estimator_record", return_value={"verified": True}) as verify,
            ):
                estimator, record = baseline.prepare_estimator(runner)
                second_estimator, second_record = baseline.prepare_estimator(runner)
            self.assertEqual(record["source"], "baseline-dependency")
            self.assertEqual(second_record["source"], "baseline-dependency")
            self.assertEqual(second_estimator, estimator)
            self.assertEqual([name for name, _ in runner.calls], ["estimator-clone", "estimator-checkout"])
            checkout_command = dict(runner.calls)["estimator-checkout"]
            self.assertIn("f31b86fe490ab11abb4a69efa13007583791e10a", checkout_command)
            self.assertTrue((checkout / ".cache" / "lattice-estimator").is_dir())
            command = baseline.container_build_arguments("gcc", runner.output_root, estimator=estimator)
            self.assertIn(
                f"type=bind,source={estimator},target=/work/.cache/lattice-estimator,readonly",
                command,
            )
            self.assertEqual(verify.call_count, 2)

            (checkout / ".cache" / "lattice-estimator" / ".git").mkdir()
            runner = FakeRunner(Path(directory) / "other-output")
            with mock.patch.object(baseline, "_estimator_record", side_effect=baseline.BaselineError("changed")):
                with self.assertRaisesRegex(baseline.BaselineError, "changed"):
                    baseline.prepare_estimator(runner)
            self.assertEqual(runner.calls, [])

    def test_source_mode_rejects_hash_mismatch_before_docker(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            tarball = root / "Python-3.14.8.tgz"
            tarball.write_bytes(b"actual source")
            runner = FakeRunner(root / "output")
            with self.assertRaisesRegex(baseline.BaselineError, "SHA256 mismatch"):
                baseline.run_baseline(
                    runner,
                    skip_docker_pull=False,
                    source_tarball=tarball,
                    source_sha256="0" * 64,
                )
            self.assertEqual(runner.calls, [])

    def test_source_mode_rejects_unexpected_base_image_id(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            tarball = root / "Python-3.14.8.tgz"
            payload = b"actual source"
            tarball.write_bytes(payload)
            runner = FakeRunner(root / "output", source_base_id="sha256:wrong")
            with contextlib.redirect_stdout(io.StringIO()):
                with self.assertRaisesRegex(
                    baseline.BaselineError, "unexpected .* image ID"
                ):
                    baseline.run_baseline(
                        runner,
                        skip_docker_pull=False,
                        source_tarball=tarball,
                        source_sha256=hashlib.sha256(payload).hexdigest(),
                    )
            self.assertEqual([name for name, _ in runner.calls], ["base-image-inspect"])

    def test_source_python_requires_exact_3148_after_generic_validation(self):
        for version_info, version in (([3, 14, 7], "3.14.7"), ([3, 12, 0], "3.12.0")):
            with self.subTest(version=version):
                metadata = dict(
                    SOURCE_PYTHON_METADATA,
                    python_version=version,
                    version_info=version_info,
                )
                with mock.patch.object(
                    baseline, "validate_python", wraps=baseline.validate_python
                ) as generic_validation:
                    with self.assertRaises(baseline.BaselineError):
                        baseline.validate_source_python(metadata, "source test")
                generic_validation.assert_called_once_with(metadata, "source test")

    def test_skip_pull_does_not_suppress_later_failures(self):
        with tempfile.TemporaryDirectory() as directory:
            runner = FakeRunner(Path(directory), fail_names={"toolchain-build"})
            with contextlib.redirect_stdout(io.StringIO()):
                with self.assertRaisesRegex(
                    baseline.BaselineError, "injected failure: toolchain-build"
                ):
                    baseline.run_baseline(runner, skip_docker_pull=True)
            names = [name for name, _ in runner.calls]
            self.assertNotIn("docker-pull", names)
            self.assertIn("toolchain-build", names)

    def test_command_runner_preserves_raw_failure_log_and_argv(self):
        with tempfile.TemporaryDirectory() as directory:
            output_root = Path(directory)
            runner = baseline.CommandRunner(output_root)
            command = ["docker", "run", "--network", "none", "image", "gcc"]

            def fail(argv, **kwargs):
                if argv[:2] == ["docker", "ps"]:
                    return subprocess.CompletedProcess(argv, 0, stdout=b"")
                kwargs["stdout"].write(b"raw compiler failure\n")
                return subprocess.CompletedProcess(argv, 23)

            with mock.patch.object(
                baseline.subprocess, "run", side_effect=fail
            ) as subprocess_run:
                with self.assertRaisesRegex(baseline.BaselineError, "exit 23"):
                    runner.run("build-gcc", command)
            main_call = subprocess_run.call_args_list[0]
            self.assertFalse(main_call.kwargs.get("shell", False))
            actual_command = main_call.args[0]
            self.assertEqual(actual_command[:2], command[:2])
            self.assertEqual(actual_command[2], "--name")
            self.assertEqual(actual_command[4:], command[2:])
            self.assertEqual(main_call.kwargs["timeout"], 3600.0)
            self.assertEqual(
                (output_root / "logs" / "build-gcc.log").read_bytes(),
                b"raw compiler failure\n",
            )
            record = json.loads(
                (output_root / "commands.jsonl").read_text(encoding="utf-8").strip()
            )
            self.assertEqual(record["argv"], actual_command)
            self.assertEqual(record["returncode"], 23)
            self.assertEqual(record["expected_returncodes"], [0])
            self.assertFalse(record["timed_out"])
            self.assertEqual(record["terminal_state"], "exited")
            self.assertTrue(record["container"]["cleanup_verified"])

    def test_command_runner_accepts_only_explicit_expected_nonzero_exit(self):
        with tempfile.TemporaryDirectory() as directory:
            output_root = Path(directory)
            runner = baseline.CommandRunner(output_root)
            command = ["python", "-c", "leak control"]

            def leak(argv, **kwargs):
                kwargs["stdout"].write(b"LeakSanitizer: detected memory leaks\n")
                return subprocess.CompletedProcess(argv, 23)

            with mock.patch.object(baseline.subprocess, "run", side_effect=leak):
                output = runner.run(
                    "leak-control", command, expected_returncodes=[23]
                )
            self.assertEqual(output, "LeakSanitizer: detected memory leaks\n")
            self.assertEqual(runner.records[0]["returncode"], 23)
            self.assertEqual(runner.records[0]["expected_returncodes"], [23])
            self.assertFalse(runner.records[0]["timed_out"])
            record = json.loads(
                (output_root / "commands.jsonl").read_text(encoding="utf-8").strip()
            )
            self.assertEqual(record["argv"], command)
            self.assertEqual(record["returncode"], 23)
            self.assertEqual(record["expected_returncodes"], [23])

    def test_command_runner_timeout_forces_and_verifies_container_cleanup(self):
        with tempfile.TemporaryDirectory() as directory:
            output_root = Path(directory)
            runner = baseline.CommandRunner(output_root, timeout=12.5)
            calls = []

            def execute(argv, **kwargs):
                calls.append(argv)
                if argv[:2] == ["docker", "run"]:
                    raise subprocess.TimeoutExpired(argv, kwargs["timeout"], output=b"partial")
                if argv[:2] == ["docker", "ps"]:
                    remaining = b"container-id\n" if len(calls) == 2 else b""
                    return subprocess.CompletedProcess(argv, 0, stdout=remaining)
                return subprocess.CompletedProcess(argv, 0, stdout=b"removed\n")

            with mock.patch.object(baseline.subprocess, "run", side_effect=execute):
                with self.assertRaisesRegex(baseline.BaselineError, "timed out after 12.5"):
                    runner.run("slow-control", ["docker", "run", "image", "test"])
            self.assertEqual(
                [call[:2] for call in calls],
                [["docker", "run"], ["docker", "ps"], ["docker", "rm"], ["docker", "ps"]],
            )
            record = runner.records[0]
            self.assertIsNone(record["returncode"])
            self.assertTrue(record["timed_out"])
            self.assertEqual(record["terminal_state"], "timed-out")
            self.assertEqual(record["timeout_seconds"], 12.5)
            self.assertTrue(record["container"]["forced_removal"])
            self.assertTrue(record["container"]["cleanup_verified"])
            self.assertEqual(record["container"]["status"], "verified-absent")
            persisted = json.loads((output_root / "commands.jsonl").read_text(encoding="utf-8"))
            self.assertEqual(persisted, record)

    def test_command_runner_unverified_cleanup_rejects_otherwise_successful_command(self):
        with tempfile.TemporaryDirectory() as directory:
            output_root = Path(directory)
            runner = baseline.CommandRunner(output_root)

            def execute(argv, **kwargs):
                if argv[:2] == ["docker", "run"]:
                    return subprocess.CompletedProcess(argv, 0)
                return subprocess.CompletedProcess(argv, 1, stdout=b"daemon unavailable\n")

            with mock.patch.object(baseline.subprocess, "run", side_effect=execute):
                with self.assertRaisesRegex(baseline.BaselineError, "cleanup could not be verified"):
                    runner.run("unclean", ["docker", "run", "image", "test"])
            record = runner.records[0]
            self.assertEqual(record["returncode"], 0)
            self.assertFalse(record["timed_out"])
            self.assertFalse(record["container"]["cleanup_verified"])
            self.assertEqual(record["container"]["status"], "cleanup-unverified")

    def test_command_runner_hard_interrupt_persists_interrupted_terminal_record(self):
        with tempfile.TemporaryDirectory() as directory:
            output_root = Path(directory)
            runner = baseline.CommandRunner(output_root)

            def execute(argv, **kwargs):
                if argv[:2] == ["docker", "run"]:
                    raise KeyboardInterrupt()
                return subprocess.CompletedProcess(argv, 0, stdout=b"")

            with mock.patch.object(baseline.subprocess, "run", side_effect=execute):
                with self.assertRaises(KeyboardInterrupt):
                    runner.run("interrupted", ["docker", "run", "image", "test"])
            record = runner.records[0]
            self.assertIsNone(record["returncode"])
            self.assertFalse(record["timed_out"])
            self.assertEqual(record["terminal_state"], "interrupted")
            self.assertTrue(record["container"]["cleanup_verified"])
            persisted = json.loads((output_root / "commands.jsonl").read_text(encoding="utf-8"))
            self.assertEqual(persisted, record)

    def test_command_runner_interrupt_during_cleanup_is_not_a_success(self):
        with tempfile.TemporaryDirectory() as directory:
            output_root = Path(directory)
            runner = baseline.CommandRunner(output_root)
            with (
                mock.patch.object(
                    baseline.subprocess,
                    "run",
                    return_value=subprocess.CompletedProcess(["docker", "run"], 0),
                ),
                mock.patch.object(runner, "_clean_container", side_effect=KeyboardInterrupt),
            ):
                with self.assertRaises(KeyboardInterrupt):
                    runner.run("cleanup-interrupt", ["docker", "run", "image", "test"])
            record = runner.records[0]
            self.assertEqual(record["returncode"], 0)
            self.assertEqual(record["terminal_state"], "interrupted")
            self.assertFalse(record["container"]["cleanup_verified"])
            self.assertIn("cleanup_error", record)
            persisted = json.loads((output_root / "commands.jsonl").read_text(encoding="utf-8"))
            self.assertEqual(persisted, record)

    def test_command_runner_timeout_configuration_is_validated(self):
        with tempfile.TemporaryDirectory() as directory:
            for value in (0, -1, float("inf"), float("nan")):
                with self.subTest(value=value):
                    with self.assertRaises(ValueError):
                        baseline.CommandRunner(Path(directory), timeout=value)
            with self.assertRaises(TypeError):
                baseline.CommandRunner(Path(directory), timeout=True)

    def test_main_failure_atomically_writes_failed_summary(self):
        with tempfile.TemporaryDirectory() as directory:
            output_root = Path(directory) / "baseline"
            with mock.patch.object(
                baseline,
                "run_baseline",
                side_effect=baseline.BaselineError("injected build failure"),
            ):
                with contextlib.redirect_stderr(io.StringIO()):
                    returncode = baseline.main(
                        ["--output-root", str(output_root), "--skip-docker-pull"]
                    )
            self.assertEqual(returncode, 1)
            summary = json.loads(
                (output_root / "summary.json").read_text(encoding="utf-8")
            )
            self.assertEqual(summary["status"], "failed")
            self.assertIn("injected build failure", summary["error"])
            self.assertTrue(summary["scope"]["build_only"])
            self.assertEqual(summary["scope"]["release_checks"], "not_run")
            self.assertFalse(summary["scope"]["security_certification"])
            self.assertEqual(list(output_root.glob(".summary.json.*.tmp")), [])


if __name__ == "__main__":
    unittest.main()
