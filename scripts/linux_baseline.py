from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
import uuid
from typing import Any, Sequence

ROOT = Path(__file__).resolve().parent.parent
BASE_IMAGE = "python:3.14-bookworm"
TOOLCHAIN_IMAGE = "vcb-kem-linux-314-baseline:local"
SOURCE_BASE_IMAGE = "localhost/vcb-sage:verified"
SOURCE_BASE_IMAGE_ID = "sha256:4562582e9da21605ce1507932effb548d44888ed9e35ec768616049e6776391d"
SOURCE_TOOLCHAIN_IMAGE = "vcb-kem-linux-314-source-baseline:local"
SOURCE_FREE_TOOLCHAIN_IMAGE = "vcb-kem-linux-314-free-threaded-source-baseline:local"
SOURCE_PYTHON_VERSION = "3.14.8"
SOURCE_URL = "https://www.python.org/ftp/python/3.14.8/Python-3.14.8.tgz"
COMPILERS = ("gcc", "clang")
DIGEST_PATTERN = re.compile(r"sha256:[0-9a-f]{64}")
SHA256_PATTERN = re.compile(r"[0-9a-fA-F]{64}")
PULL_DIGEST_PATTERN = re.compile(r"^Digest: (sha256:[0-9a-f]{64})\s*$", re.MULTILINE)
PYTHON_METADATA_CODE = """\
import json
import platform
import sys
import sysconfig
print(json.dumps({
    "build_config": {
        "CC": sysconfig.get_config_var("CC"),
        "CFLAGS": sysconfig.get_config_var("CFLAGS"),
        "CONFIG_ARGS": sysconfig.get_config_var("CONFIG_ARGS"),
        "LDFLAGS": sysconfig.get_config_var("LDFLAGS"),
        "Py_ENABLE_SHARED": sysconfig.get_config_var("Py_ENABLE_SHARED"),
        "SOABI": sysconfig.get_config_var("SOABI"),
        "prefix": sysconfig.get_config_var("prefix"),
    },
    "implementation": platform.python_implementation(),
    "gil_disabled": bool(sysconfig.get_config_var("Py_GIL_DISABLED")),
    "libc": platform.libc_ver(),
    "machine": platform.machine(),
    "platform": platform.platform(),
    "python_build": platform.python_build(),
    "python_executable": sys.executable,
    "python_version": platform.python_version(),
    "release": platform.release(),
    "system": platform.system(),
    "version": sys.version,
    "version_info": list(sys.version_info[:3]),
}, sort_keys=True))
"""


class BaselineError(RuntimeError):
    pass


def utc_now() -> str:
    return datetime.now(timezone.utc).isoformat()


def atomic_write_json(path: Path, value: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    descriptor, temporary_name = tempfile.mkstemp(
        dir=path.parent, prefix=f".{path.name}.", suffix=".tmp"
    )
    try:
        with os.fdopen(descriptor, "w", encoding="utf-8", newline="\n") as stream:
            json.dump(
                value,
                stream,
                ensure_ascii=False,
                allow_nan=False,
                indent=2,
                sort_keys=True,
            )
            stream.write("\n")
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary_name, path)
    except BaseException:
        try:
            os.unlink(temporary_name)
        except FileNotFoundError:
            pass
        raise


DEFAULT_COMMAND_TIMEOUT = 3600.0


def validate_command_timeout(value: float) -> float:
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise TypeError("command timeout must be a number of seconds")
    if not math.isfinite(value) or value <= 0:
        raise ValueError("command timeout must be finite and greater than zero")
    return float(value)


class CommandRunner:
    DEFAULT_TIMEOUT_SECONDS = DEFAULT_COMMAND_TIMEOUT
    CLEANUP_TIMEOUT_SECONDS = 30.0

    def __init__(
        self, output_root: Path, timeout: float = DEFAULT_COMMAND_TIMEOUT
    ) -> None:
        self.output_root = output_root
        self.timeout = validate_command_timeout(timeout)
        self.log_root = output_root / "logs"
        self.log_root.mkdir(parents=True, exist_ok=True)
        self.command_log = output_root / "commands.jsonl"
        self.command_log.write_text("", encoding="utf-8")
        self.records: list[dict[str, Any]] = []

    _validate_timeout = staticmethod(validate_command_timeout)

    @staticmethod
    def _container_name(name: str) -> str:
        label = re.sub(r"[^A-Za-z0-9_.-]+", "-", name).strip("-.") or "command"
        return f"vcb-kem-{label[:80]}-{uuid.uuid4().hex}"

    @staticmethod
    def _output_text(value: Any) -> str:
        if value is None:
            return ""
        if isinstance(value, bytes):
            return value.decode("utf-8", errors="replace")
        return str(value)

    def _container_command(self, argv: Sequence[str]) -> tuple[dict[str, Any], BaseException | None]:
        command = [str(argument) for argument in argv]
        started = time.monotonic()
        record: dict[str, Any] = {
            "argv": command,
            "returncode": None,
            "timed_out": False,
            "terminal_state": "start-failed",
            "duration_seconds": 0.0,
        }
        error: BaseException | None = None
        try:
            result = subprocess.run(
                command,
                cwd=ROOT,
                stdin=subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                check=False,
                timeout=self.CLEANUP_TIMEOUT_SECONDS,
            )
            record["returncode"] = result.returncode
            record["terminal_state"] = "exited"
            record["output"] = self._output_text(result.stdout)[-4096:]
        except subprocess.TimeoutExpired as exception:
            error = exception
            record["timed_out"] = True
            record["terminal_state"] = "timed-out"
            record["output"] = self._output_text(exception.output)[-4096:]
        except OSError as exception:
            error = exception
        except BaseException as exception:
            error = exception
            record["terminal_state"] = "interrupted"
        record["duration_seconds"] = round(time.monotonic() - started, 6)
        record["finished_at"] = utc_now()
        if error is not None:
            record["error"] = str(error)
        return record, error

    def _clean_container(self, name: str) -> tuple[dict[str, Any], BaseException | None]:
        container: dict[str, Any] = {
            "name": name,
            "auto_remove_requested": True,
            "forced_removal": False,
            "cleanup_verified": False,
            "status": "cleanup-unverified",
            "commands": [],
        }
        interrupt: BaseException | None = None
        verify_argv = [
            "docker",
            "ps",
            "--all",
            "--filter",
            f"name=^/{name}$",
            "--format",
            "{{.ID}}",
        ]
        verification, error = self._container_command(verify_argv)
        container["commands"].append(verification)
        if interrupt is None and error is not None and not isinstance(error, Exception):
            interrupt = error
        absent = (
            verification["returncode"] == 0
            and not verification["timed_out"]
            and not verification.get("output", "").strip()
        )
        if not absent and interrupt is None:
            container["forced_removal"] = True
            removal, error = self._container_command(["docker", "rm", "--force", name])
            container["commands"].append(removal)
            if error is not None and not isinstance(error, Exception):
                interrupt = error
            if interrupt is None:
                verification, error = self._container_command(verify_argv)
                container["commands"].append(verification)
                if error is not None and not isinstance(error, Exception):
                    interrupt = error
                absent = (
                    verification["returncode"] == 0
                    and not verification["timed_out"]
                    and not verification.get("output", "").strip()
                )
        container["cleanup_verified"] = absent
        container["status"] = "verified-absent" if absent else "cleanup-unverified"
        return container, interrupt

    def run(
        self,
        name: str,
        argv: Sequence[str],
        *,
        expected_returncodes: Sequence[int] | None = None,
        timeout: float | None = None,
    ) -> str:
        expected = (0,) if expected_returncodes is None else tuple(expected_returncodes)
        if not expected:
            raise ValueError("expected_returncodes must not be empty")
        if any(isinstance(code, bool) or not isinstance(code, int) for code in expected):
            raise TypeError("expected_returncodes must contain integers")
        selected_timeout = self.timeout if timeout is None else self._validate_timeout(timeout)
        command = [str(argument) for argument in argv]
        container_name = None
        if len(command) >= 2 and command[:2] == ["docker", "run"]:
            if "--name" in command:
                raise ValueError("CommandRunner assigns the Docker container name")
            container_name = self._container_name(name)
            command[2:2] = ["--name", container_name]
        log_path = self.log_root / f"{name}.log"
        relative_log = log_path.relative_to(self.output_root).as_posix()
        print(f"[linux-baseline] {name}: {json.dumps(command, ensure_ascii=False)}", flush=True)
        started_at = utc_now()
        started = time.monotonic()
        error: BaseException | None = None
        timed_out = False
        process_started = False
        terminal_state = "start-failed"
        with log_path.open("wb") as log:
            try:
                process_started = True
                result = subprocess.run(
                    command,
                    cwd=ROOT,
                    stdin=subprocess.DEVNULL,
                    stdout=log,
                    stderr=subprocess.STDOUT,
                    check=False,
                    timeout=selected_timeout,
                )
                returncode: int | None = result.returncode
                terminal_state = "exited"
            except subprocess.TimeoutExpired as exception:
                returncode = None
                error = exception
                timed_out = True
                terminal_state = "timed-out"
                log.write(
                    f"command timed out after {selected_timeout} seconds\n".encode(
                        "utf-8", errors="replace"
                    )
                )
            except OSError as exception:
                returncode = None
                error = exception
                process_started = False
                log.write(f"failed to execute: {exception}\n".encode("utf-8", errors="replace"))
            except BaseException as exception:
                returncode = None
                error = exception
                terminal_state = "interrupted"
                log.write(
                    f"command interrupted: {type(exception).__name__}\n".encode(
                        "utf-8", errors="replace"
                    )
                )
        container = None
        cleanup_interrupt = None
        if container_name is not None:
            if process_started:
                try:
                    container, cleanup_interrupt = self._clean_container(container_name)
                except BaseException as exception:
                    cleanup_interrupt = exception
                    container = {
                        "name": container_name,
                        "auto_remove_requested": True,
                        "forced_removal": False,
                        "cleanup_verified": False,
                        "status": "cleanup-unverified",
                        "commands": [],
                    }
            else:
                container = {
                    "name": container_name,
                    "auto_remove_requested": True,
                    "forced_removal": False,
                    "cleanup_verified": False,
                    "status": "process-not-started",
                    "commands": [],
                }
        if cleanup_interrupt is not None and terminal_state == "exited":
            terminal_state = "interrupted"
        record = {
            "name": name,
            "argv": command,
            "cwd": str(ROOT),
            "log": relative_log,
            "started_at": started_at,
            "finished_at": utc_now(),
            "duration_seconds": round(time.monotonic() - started, 6),
            "timeout_seconds": selected_timeout,
            "timed_out": timed_out,
            "terminal_state": terminal_state,
            "returncode": returncode,
            "expected_returncodes": list(expected),
        }
        if container is not None:
            record["container"] = container
        if error is not None:
            record["error"] = str(error)
        if cleanup_interrupt is not None:
            record["cleanup_error"] = str(cleanup_interrupt)
        self.records.append(record)
        with self.command_log.open("a", encoding="utf-8", newline="\n") as stream:
            stream.write(json.dumps(record, ensure_ascii=False, sort_keys=True) + "\n")
        if error is not None and not isinstance(error, Exception):
            raise error
        if cleanup_interrupt is not None:
            raise cleanup_interrupt
        if timed_out:
            cleanup_status = container["status"] if container is not None else "not-a-container"
            raise BaselineError(
                f"{name} timed out after {selected_timeout} seconds; "
                f"container cleanup: {cleanup_status}; see {log_path}"
            )
        if isinstance(error, OSError):
            raise BaselineError(f"{name} failed to execute; see {log_path}") from error
        if container is not None and not container["cleanup_verified"]:
            raise BaselineError(
                f"{name} container cleanup could not be verified; see {log_path}"
            )
        if returncode not in expected:
            detail = f" (exit {returncode})" if returncode is not None else ""
            raise BaselineError(f"{name} failed{detail}; see {log_path}")
        return log_path.read_text(encoding="utf-8", errors="replace")


def parse_json_output(text: str, description: str) -> Any:
    try:
        return json.loads(text)
    except json.JSONDecodeError as exception:
        raise BaselineError(f"invalid JSON from {description}: {exception}") from exception


def one_inspected_image(value: Any) -> dict[str, Any]:
    if not isinstance(value, list) or len(value) != 1 or not isinstance(value[0], dict):
        raise BaselineError("docker image inspect did not return exactly one image")
    return value[0]


def resolve_repo_digest(
    inspect: dict[str, Any], pull_output: str = "", base_image: str = BASE_IMAGE
) -> tuple[str, str]:
    if not isinstance(base_image, str) or not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._:/-]*", base_image):
        raise BaselineError("invalid base image reference")
    repo_digests = inspect.get("RepoDigests")
    if not isinstance(repo_digests, list):
        raise BaselineError(f"{base_image} has no local repo digest; run without --skip-docker-pull")
    repositories = (
        {"python", "library/python", "docker.io/library/python"}
        if base_image == BASE_IMAGE
        else {base_image.rsplit(":", 1)[0]}
    )
    candidates = []
    for reference in repo_digests:
        if not isinstance(reference, str) or "@" not in reference:
            continue
        repository, digest = reference.rsplit("@", 1)
        if repository in repositories and DIGEST_PATTERN.fullmatch(digest):
            candidates.append((repository, digest))
    pull_digests = PULL_DIGEST_PATTERN.findall(pull_output)
    if pull_digests:
        digest = pull_digests[-1]
        matching = [item for item in candidates if item[1] == digest]
        if not matching:
            raise BaselineError("the pull digest is absent from the inspected image RepoDigests")
        repository = matching[0][0]
    else:
        unique_digests = {digest for _, digest in candidates}
        if len(unique_digests) != 1:
            raise BaselineError(
                f"expected one actual repo digest for {base_image}, found {len(unique_digests)}"
            )
        digest = unique_digests.pop()
        repository = next(item[0] for item in candidates if item[1] == digest)
    return f"{repository}@{digest}", digest


def image_id(inspect: dict[str, Any], description: str) -> str:
    identifier = inspect.get("Id")
    if not isinstance(identifier, str) or not identifier:
        raise BaselineError(f"{description} did not report an actual image ID")
    print(f"[linux-baseline] {description} image ID: {identifier}", flush=True)
    return identifier


def image_summary(inspect: dict[str, Any]) -> dict[str, Any]:
    keys = ("Id", "RepoTags", "RepoDigests", "Created", "Os", "Architecture", "Variant")
    summary = {key: inspect[key] for key in keys if key in inspect}
    config = inspect.get("Config")
    if isinstance(config, dict) and isinstance(config.get("Labels"), dict):
        summary["Labels"] = config["Labels"]
    return summary


def verify_source_tarball(path: Path, expected_sha256: str) -> tuple[str, int]:
    if not SHA256_PATTERN.fullmatch(expected_sha256):
        raise BaselineError("--source-sha256 must be exactly 64 hexadecimal characters")
    if not path.is_file():
        raise BaselineError(f"source tarball is not a file: {path}")
    digest = hashlib.sha256()
    size = 0
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
            size += len(chunk)
    actual_sha256 = digest.hexdigest()
    if actual_sha256 != expected_sha256.lower():
        raise BaselineError(
            f"source tarball SHA256 mismatch: expected {expected_sha256.lower()}, "
            f"actual {actual_sha256}"
        )
    return actual_sha256, size


def validate_source_base(inspect: dict[str, Any]) -> str:
    identifier = image_id(inspect, "source base")
    if identifier != SOURCE_BASE_IMAGE_ID:
        raise BaselineError(
            f"unexpected {SOURCE_BASE_IMAGE} image ID: {identifier}; "
            f"required {SOURCE_BASE_IMAGE_ID}"
        )
    if inspect.get("Os") != "linux" or inspect.get("Architecture") != "amd64":
        raise BaselineError("the source base image must be Linux/amd64")
    return identifier


def validate_source_base_repository(
    inspect: dict[str, Any],
    base_image: str,
    expected_digest: str,
    pull_output: str,
) -> tuple[str, str]:
    if base_image == SOURCE_BASE_IMAGE:
        raise BaselineError("the prepared local source base uses its fixed image ID")
    if not isinstance(expected_digest, str) or not DIGEST_PATTERN.fullmatch(expected_digest):
        raise BaselineError("an alternate source base requires sha256:<64 lowercase hex characters>")
    repo_digest, digest = resolve_repo_digest(inspect, pull_output, base_image)
    if digest != expected_digest:
        raise BaselineError(
            f"source base digest mismatch: expected {expected_digest}, actual {digest}"
        )
    identifier = image_id(inspect, "source base")
    if inspect.get("Os") != "linux" or inspect.get("Architecture") != "amd64":
        raise BaselineError("the source base image must be Linux/amd64")
    return identifier, repo_digest


def source_toolchain_image_name(
    source_base_image: str, source_base_digest: str | None, free_threaded: bool
) -> str:
    image = SOURCE_FREE_TOOLCHAIN_IMAGE if free_threaded else SOURCE_TOOLCHAIN_IMAGE
    if source_base_image == SOURCE_BASE_IMAGE:
        if source_base_digest is not None:
            raise BaselineError("--source-base-digest requires an alternate source base image")
        return image
    if not isinstance(source_base_image, str) or not re.fullmatch(
        r"[A-Za-z0-9][A-Za-z0-9._:/-]*", source_base_image
    ):
        raise BaselineError("invalid source base image reference")
    if not isinstance(source_base_digest, str) or not DIGEST_PATTERN.fullmatch(source_base_digest):
        raise BaselineError("an alternate source base requires --source-base-digest")
    return f"{image}-{source_base_digest.split(':', 1)[1][:16]}"


def validate_python(
    metadata: Any,
    description: str,
    platform: str | None = None,
    expected_gil_disabled: bool | None = None,
) -> dict[str, Any]:
    if not isinstance(metadata, dict):
        raise BaselineError(f"{description} Python metadata is not an object")
    version_info = metadata.get("version_info")
    if (
        metadata.get("implementation") != "CPython"
        or not isinstance(version_info, list)
        or version_info[:2] != [3, 14]
        or metadata.get("system") != "Linux"
    ):
        raise BaselineError(f"{description} is not CPython 3.14 on Linux: {metadata}")
    if platform is not None:
        expected = {"linux/amd64": "x86_64", "linux/arm64": "aarch64"}.get(platform)
        if expected is None:
            raise BaselineError(f"unsupported Docker platform: {platform}")
        if str(metadata.get("machine", "")).lower() != expected:
            raise BaselineError(
                f"{description} Python machine {metadata.get('machine')!r} does not match {platform}"
            )
    if (
        expected_gil_disabled is not None
        and metadata.get("gil_disabled") is not expected_gil_disabled
    ):
        raise BaselineError(
            f"{description} Python GIL configuration does not match the requested build: "
            f"{metadata.get('gil_disabled')!r}"
        )
    return metadata


def validate_source_python(
    metadata: Any, description: str, expected_gil_disabled: bool | None = None
) -> dict[str, Any]:
    if expected_gil_disabled is None:
        metadata = validate_python(metadata, description)
    else:
        metadata = validate_python(
            metadata, description, expected_gil_disabled=expected_gil_disabled
        )
    if (
        metadata.get("python_version") != SOURCE_PYTHON_VERSION
        or metadata["version_info"][:3] != [3, 14, 8]
    ):
        raise BaselineError(
            f"{description} is not CPython {SOURCE_PYTHON_VERSION}: {metadata}"
        )
    return metadata


def validate_image_platform(
    inspect: dict[str, Any], platform: str | None, description: str
) -> bool:
    if platform is None:
        return True
    expected = {"linux/amd64": "amd64", "linux/arm64": "arm64"}.get(platform)
    if expected is None:
        raise BaselineError(f"unsupported Docker platform: {platform}")
    actual_os = inspect.get("Os")
    actual_architecture = inspect.get("Architecture")
    if not actual_os and not actual_architecture:
        return False
    if actual_os != "linux" or actual_architecture != expected:
        raise BaselineError(
            f"{description} image platform is not {platform}: "
            f"{actual_os}/{actual_architecture}"
        )
    return True


def validate_registry_platform(
    runner: CommandRunner, base_image: str, digest: str, platform: str
) -> None:
    output = runner.run(
        "base-registry-manifest",
        ["docker", "buildx", "imagetools", "inspect", base_image],
    )
    digests = re.findall(r"(?m)^Digest:\s+(sha256:[0-9a-f]{64})\s*$", output)
    if digest not in digests:
        raise BaselineError("registry manifest digest differs from the pulled image RepoDigest")
    platforms = re.findall(r"(?m)^\s*Platform:\s+(\S+)\s*$", output)
    if not any(item == platform or item.startswith(platform + "/") for item in platforms):
        raise BaselineError(f"registry manifest does not provide {platform}: {platforms}")


def docker_run_arguments(
    image: str, command: Sequence[str], platform: str | None = None
) -> list[str]:
    arguments = ["docker", "run", "--rm", "--pull=never"]
    if platform is not None:
        arguments.append(f"--platform={platform}")
    arguments.extend([
        "--network",
        "none",
        "--env",
        "PYTHONDONTWRITEBYTECODE=1",
        "--env",
        "HOME=/tmp",
        image,
        *command,
    ])
    return arguments


def python_metadata(
    runner: CommandRunner,
    name: str,
    image: str,
    source: bool = False,
    platform: str | None = None,
    expected_gil_disabled: bool | None = None,
) -> dict[str, Any]:
    output = runner.run(
        name,
        docker_run_arguments(image, ["python", "-c", PYTHON_METADATA_CODE], platform=platform),
    )
    metadata = parse_json_output(output, name)
    if source:
        return validate_source_python(
            metadata, name, expected_gil_disabled=expected_gil_disabled
        )
    return validate_python(
        metadata, name, platform, expected_gil_disabled=expected_gil_disabled
    )


def extract_stdout_summary(log_text: str) -> Any | None:
    stripped = log_text.strip()
    if not stripped:
        return None
    try:
        return json.loads(stripped)
    except json.JSONDecodeError:
        pass
    decoder = json.JSONDecoder()
    starts = [index for index, character in enumerate(log_text) if character in "{["]
    for index in reversed(starts):
        try:
            value, end = decoder.raw_decode(log_text[index:])
        except json.JSONDecodeError:
            continue
        if not log_text[index + end :].strip():
            return value
    for line in reversed(log_text.splitlines()):
        line = line.strip()
        if not line or line[0] not in "{[":
            continue
        try:
            return json.loads(line)
        except json.JSONDecodeError:
            continue
    return None


def collect_build_summary(build_root: Path, log_text: str, output_root: Path) -> dict[str, Any]:
    summaries: list[dict[str, Any]] = []
    candidates = sorted(
        path
        for path in build_root.rglob("*.json")
        if path.is_file() and "summary" in path.stem.lower()
    )
    for path in candidates:
        try:
            value = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exception:
            raise BaselineError(f"cannot read build summary {path}: {exception}") from exception
        summaries.append(
            {
                "source": path.relative_to(output_root).as_posix(),
                "data": value,
            }
        )
    stdout_summary = extract_stdout_summary(log_text)
    if stdout_summary is not None:
        summaries.append({"source": "stdout", "data": stdout_summary})
    if not summaries:
        raise BaselineError(
            f"build-only produced no machine-readable summary in {build_root} or stdout"
        )

    def priority(item: dict[str, Any]) -> int:
        name = Path(item["source"]).name
        if name == "build-summary.json":
            return 0
        if name in {"build-only-summary.json", "build_only-summary.json"}:
            return 1
        if name == "summary.json":
            return 2
        if item["source"] == "stdout":
            return 4
        return 3

    selected = min(summaries, key=priority)
    return {"selected": selected, "all": summaries}


def build_arguments(compiler: str) -> list[str]:
    return [
        "python",
        "/work/scripts/build.py",
        "--output-root",
        f"/out/{compiler}",
        "--compiler",
        compiler,
        "--build-only",
    ]


def bind_output_user() -> list[str]:
    """Write private bind-mounted evidence as the Linux runner that reads it."""
    if sys.platform != "linux":
        return []
    return ["--user", f"{os.geteuid()}:{os.getegid()}"]


def container_build_arguments(
    compiler: str,
    output_root: Path,
    toolchain_image: str = TOOLCHAIN_IMAGE,
    estimator: Path | None = None,
    platform: str | None = None,
) -> list[str]:
    environment = {
        "PYTHONDONTWRITEBYTECODE": "1",
        "HOME": "/tmp",
        "CC": compiler,
        "GIT_CONFIG_COUNT": "2",
        "GIT_CONFIG_KEY_0": "safe.directory",
        "GIT_CONFIG_VALUE_0": "/work",
        "GIT_CONFIG_KEY_1": "safe.directory",
        "GIT_CONFIG_VALUE_1": "/work/.cache/lattice-estimator",
    }
    if compiler == "gcc":
        # GCC can merge the final zero stores of distinct cleanup paths. Keep
        # each call site attributable in DWARF for the per-line native audit.
        environment["CFLAGS"] = "-fno-crossjumping"
    elif compiler == "clang":
        # Keep the scalar clearing loop and distinct cleanup tails visible.
        environment["CFLAGS"] = "-fno-unroll-loops -mllvm -enable-tail-merge=false -momit-leaf-frame-pointer"
    command = ["docker", "run", "--rm", "--pull=never"]
    if platform is not None:
        command.append(f"--platform={platform}")
    command.extend([
        *bind_output_user(),
        "--network",
        "none",
        "--workdir",
        "/work",
        "--mount",
        f"type=bind,source={ROOT},target=/work,readonly",
        "--mount",
        f"type=bind,source={output_root},target=/out",
    ])
    if estimator is not None:
        command.extend([
            "--mount",
            f"type=bind,source={estimator},target=/work/.cache/lattice-estimator,readonly",
        ])
    for name, value in environment.items():
        command.extend(["--env", f"{name}={value}"])
    command.extend([toolchain_image, *build_arguments(compiler)])
    return command


def source_toolchain_build_arguments(
    tarball: Path,
    source_sha256: str,
    free_threaded: bool = False,
    source_base_image: str = SOURCE_BASE_IMAGE,
    source_base_digest: str | None = None,
) -> list[str]:
    toolchain_image = source_toolchain_image_name(
        source_base_image, source_base_digest, free_threaded
    )
    base_reference = (
        SOURCE_BASE_IMAGE
        if source_base_image == SOURCE_BASE_IMAGE
        else f"{source_base_image}@{source_base_digest}"
    )
    return [
        "docker",
        "build",
        "--pull=false",
        "--progress=plain",
        "--file",
        str(ROOT / "scripts" / "linux-314-source.Dockerfile"),
        "--build-arg",
        f"BASE_IMAGE={base_reference}",
        "--build-arg",
        f"SOURCE_TARBALL={tarball.name}",
        "--build-arg",
        f"SOURCE_SHA256={source_sha256}",
        "--build-arg",
        f"SOURCE_URL={SOURCE_URL}",
        *(
            ["--build-arg", "PYTHON_CONFIGURE_FLAGS=--disable-gil"]
            if free_threaded
            else []
        ),
        "--tag",
        toolchain_image,
        str(tarball.parent),
    ]


def _estimator_record(path: Path) -> dict[str, Any]:
    if str(ROOT) not in sys.path:
        sys.path.insert(0, str(ROOT))
    from analysis import source_manifest

    path = path.resolve()
    original = source_manifest.ESTIMATOR
    try:
        source_manifest.ESTIMATOR = path
        commit = source_manifest.git("rev-parse", "HEAD").decode().strip()
        normalized, matches = source_manifest.estimator_source_comparison()
    finally:
        source_manifest.ESTIMATOR = original
    if commit != source_manifest.EXPECTED_COMMIT or not matches:
        raise BaselineError(
            f"estimator at {path} does not match {source_manifest.EXPECTED_COMMIT} "
            "and its normalized Python source bytes"
        )
    return {
        "path": str(path),
        "repository": "https://github.com/malb/lattice-estimator",
        "commit": commit,
        "verified": True,
        "normalized_python_source_sha256": source_manifest.hash_tree(normalized),
    }


def prepare_estimator(runner: CommandRunner) -> tuple[Path, dict[str, Any]]:
    local = (ROOT / ".cache" / "lattice-estimator").resolve()
    try:
        if local.exists():
            if not local.is_dir():
                raise BaselineError(f"estimator path is not a directory: {local}")
            if (local / ".git").exists() or any(local.iterdir()):
                record = _estimator_record(local)
                record["source"] = "existing-worktree"
                return local, record
        local.mkdir(parents=True, exist_ok=True)
        dependency = runner.output_root / "dependencies" / "lattice-estimator"
        if not dependency.exists():
            dependency.parent.mkdir(parents=True, exist_ok=True)
            runner.run(
                "estimator-clone",
                [
                    "git",
                    "clone",
                    "--no-checkout",
                    "https://github.com/malb/lattice-estimator",
                    str(dependency),
                ],
            )
            runner.run(
                "estimator-checkout",
                ["git", "-C", str(dependency), "checkout", "--detach", "f31b86fe490ab11abb4a69efa13007583791e10a"],
            )
        record = _estimator_record(dependency)
        record["source"] = "baseline-dependency"
        return dependency, record
    except (OSError, subprocess.CalledProcessError) as error:
        raise BaselineError(f"cannot prepare the pinned estimator: {error}") from error


def finish_baseline(
    runner: CommandRunner,
    base_summary: dict[str, Any],
    toolchain_image: str,
    source_details: dict[str, Any] | None = None,
    platform: str | None = None,
    expected_gil_disabled: bool | None = None,
) -> dict[str, Any]:
    output_root = runner.output_root
    estimator, estimator_record = prepare_estimator(runner)
    toolchain_inspect = one_inspected_image(
        parse_json_output(
            runner.run("toolchain-image-inspect", ["docker", "image", "inspect", toolchain_image]),
            "toolchain image inspect",
        )
    )
    inspect_platform = validate_image_platform(toolchain_inspect, platform, "toolchain")
    toolchain_id = image_id(toolchain_inspect, "toolchain")
    toolchain_python = python_metadata(
        runner,
        "toolchain-python-platform",
        toolchain_image,
        source=source_details is not None,
        platform=platform,
        expected_gil_disabled=expected_gil_disabled,
    )
    compiler_versions = {}
    for compiler in COMPILERS:
        version_output = runner.run(
            f"{compiler}-version",
            docker_run_arguments(toolchain_image, [compiler, "--version"], platform=platform),
        )
        lines = version_output.splitlines()
        if not lines:
            raise BaselineError(f"{compiler} --version produced no output")
        compiler_versions[compiler] = {
            "version": lines[0],
            "output": version_output,
        }

    builds = []
    for compiler in COMPILERS:
        build_root = output_root / compiler
        build_root.mkdir(parents=True, exist_ok=True)
        log_text = runner.run(
            f"build-{compiler}",
            container_build_arguments(compiler, output_root, toolchain_image, estimator, platform),
        )
        builds.append(
            {
                "compiler": compiler,
                "output_root": build_root.relative_to(output_root).as_posix(),
                "log": f"logs/build-{compiler}.log",
                "build_summary": collect_build_summary(build_root, log_text, output_root),
            }
        )

    toolchain_summary = {
        "reference": toolchain_image,
        "id": toolchain_id,
        "requested_platform": platform or "host-default",
        "platform_evidence": "docker-image-inspect" if inspect_platform else "python-machine",
        "inspect": image_summary(toolchain_inspect),
        "python": toolchain_python,
        "python_build_config": toolchain_python.get("build_config"),
        "compilers": compiler_versions,
    }
    result = {
        "base_image": base_summary,
        "toolchain_image": toolchain_summary,
        "builds": builds,
        "estimator": estimator_record,
    }
    if source_details is not None:
        result["source_fallback"] = source_details
    return result


def run_source_baseline(
    runner: CommandRunner,
    source_tarball: Path,
    source_sha256: str,
    free_threaded: bool = False,
    source_base_image: str = SOURCE_BASE_IMAGE,
    source_base_digest: str | None = None,
    skip_docker_pull: bool = False,
) -> dict[str, Any]:
    tarball = source_tarball.expanduser().resolve()
    actual_sha256, tarball_size = verify_source_tarball(tarball, source_sha256)
    toolchain_image = source_toolchain_image_name(
        source_base_image, source_base_digest, free_threaded
    )
    configure_flags = "--disable-gil" if free_threaded else ""
    base_reference = (
        SOURCE_BASE_IMAGE
        if source_base_image == SOURCE_BASE_IMAGE
        else f"{source_base_image}@{source_base_digest}"
    )
    pull_output = ""
    if source_base_image != SOURCE_BASE_IMAGE:
        if skip_docker_pull:
            raise BaselineError("--skip-docker-pull cannot be used with an alternate source base")
        pull_output = runner.run(
            "source-base-pull", ["docker", "pull", base_reference]
        )
    base_inspect = one_inspected_image(
        parse_json_output(
            runner.run("base-image-inspect", ["docker", "image", "inspect", base_reference]),
            "source base image inspect",
        )
    )
    if source_base_image == SOURCE_BASE_IMAGE:
        base_id = validate_source_base(base_inspect)
        repo_digest = None
    else:
        base_id, repo_digest = validate_source_base_repository(
            base_inspect, source_base_image, source_base_digest, pull_output
        )
        print(f"[linux-baseline] source base repo digest: {repo_digest}", flush=True)
    print(f"[linux-baseline] source tarball SHA256: {actual_sha256}", flush=True)
    print(f"[linux-baseline] source URL: {SOURCE_URL}", flush=True)
    runner.run(
        "toolchain-build",
        source_toolchain_build_arguments(
            tarball,
            actual_sha256,
            free_threaded,
            source_base_image=source_base_image,
            source_base_digest=source_base_digest,
        ),
    )
    base_summary = {
        "requested_reference": source_base_image,
        "id": base_id,
        "inspect": image_summary(base_inspect),
        "official_python_docker_image": False,
        "image_source": (
            "pre-existing verified local image"
            if source_base_image == SOURCE_BASE_IMAGE
            else "explicit-alternate-registry-not-independent-authenticity-proof"
        ),
    }
    if repo_digest is not None:
        base_summary.update({
            "pinned_reference": base_reference,
            "repo_digest": repo_digest,
            "pulled_by_digest": True,
        })
    source_details = {
        "url": SOURCE_URL,
        "tarball": str(tarball),
        "tarball_bytes": tarball_size,
        "sha256": actual_sha256,
        "build_context": str(tarball.parent),
        "configure_flags": configure_flags,
        "official_python_docker_image": False,
        "signature_verification": "not_performed",
        "description": (
            "Locally built CPython 3.14.8 source fallback with hash verification; "
            "not an official Docker image or an independent signature verification."
        ),
    }
    return finish_baseline(
        runner,
        base_summary,
        toolchain_image,
        source_details=source_details,
        expected_gil_disabled=free_threaded,
    )


def run_baseline(
    runner: CommandRunner,
    skip_docker_pull: bool,
    source_tarball: Path | None = None,
    source_sha256: str | None = None,
    base_image: str = BASE_IMAGE,
    platform: str | None = None,
    free_threaded: bool = False,
    source_base_image: str = SOURCE_BASE_IMAGE,
    source_base_digest: str | None = None,
) -> dict[str, Any]:
    if platform not in (None, "linux/amd64", "linux/arm64"):
        raise BaselineError(f"unsupported Docker platform: {platform}")
    if source_tarball is None and source_base_image != SOURCE_BASE_IMAGE:
        raise BaselineError("--source-base-image requires --source-tarball")
    if source_base_image == SOURCE_BASE_IMAGE and source_base_digest is not None:
        raise BaselineError("--source-base-digest requires an alternate source base image")
    if free_threaded and source_tarball is None:
        raise BaselineError(
            "--free-threaded requires explicit --source-tarball and --source-sha256"
        )
    if source_tarball is not None and (base_image != BASE_IMAGE or platform not in (None, "linux/amd64")):
        raise BaselineError("the source fallback supports only the default image on linux/amd64")
    if source_tarball is not None:
        if source_sha256 is None:
            raise BaselineError("--source-tarball requires --source-sha256")
        return run_source_baseline(
            runner,
            source_tarball,
            source_sha256,
            free_threaded=free_threaded,
            source_base_image=source_base_image,
            source_base_digest=source_base_digest,
            skip_docker_pull=skip_docker_pull,
        )
    if source_sha256 is not None:
        raise BaselineError("--source-sha256 requires --source-tarball")
    if skip_docker_pull:
        pull_output = ""
        print("[linux-baseline] skipping docker pull for local diagnostics only", flush=True)
    else:
        pull_command = ["docker", "pull"]
        if platform is not None:
            pull_command.append(f"--platform={platform}")
        pull_command.append(base_image)
        pull_output = runner.run("docker-pull", pull_command)
    base_inspect = one_inspected_image(
        parse_json_output(
            runner.run("base-image-inspect", ["docker", "image", "inspect", base_image]),
            "base image inspect",
        )
    )
    inspect_platform = validate_image_platform(base_inspect, platform, "base")
    repo_digest, digest = resolve_repo_digest(base_inspect, pull_output, base_image)
    if not inspect_platform:
        validate_registry_platform(runner, base_image, digest, platform)
    pinned_base = f"{base_image}@{digest}"
    base_id = image_id(base_inspect, "base")
    print(f"[linux-baseline] base repo digest: {repo_digest}", flush=True)
    print(f"[linux-baseline] pinned base image: {pinned_base}", flush=True)
    base_python = python_metadata(runner, "base-python-platform", pinned_base, platform=platform)
    toolchain_image = TOOLCHAIN_IMAGE if platform is None else f"{TOOLCHAIN_IMAGE}-{platform.split('/')[1]}"
    build_command = ["docker", "build"]
    if platform is not None:
        build_command.append(f"--platform={platform}")
    build_command.extend([
        "--file",
        str(ROOT / "scripts" / "linux-314.Dockerfile"),
        "--build-arg",
        f"BASE_IMAGE={pinned_base}",
        "--tag",
        toolchain_image,
        str(ROOT),
    ])
    runner.run("toolchain-build", build_command)
    base_summary = {
        "requested_reference": base_image,
        "requested_platform": platform or "host-default",
        "platform_evidence": (
            "docker-image-inspect" if inspect_platform else "registry-manifest-and-python-machine"
        ),
        "pinned_reference": pinned_base,
        "repo_digest": repo_digest,
        "digest": digest,
        "id": base_id,
        "inspect": image_summary(base_inspect),
        "python": base_python,
        "official_python_docker_image": base_image == BASE_IMAGE,
        "image_source": (
            "docker-hub-official-python"
            if base_image == BASE_IMAGE
            else "explicit-alternate-registry-not-independent-authenticity-proof"
        ),
    }
    return finish_baseline(runner, base_summary, toolchain_image, platform=platform)


def parse_arguments(argv: Sequence[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description=(
            "Run the GCC/Clang build-only baseline with CPython 3.14 on Linux. The default uses "
            "the official Docker Hub image; the explicit source fallback is neither an official "
            "Docker image nor a release/security certification."
        )
    )
    parser.add_argument("--output-root", type=Path, required=True)
    parser.add_argument(
        "--command-timeout",
        type=validate_command_timeout,
        default=DEFAULT_COMMAND_TIMEOUT,
        metavar="SECONDS",
        help="per-command timeout; Docker cleanup and absence verification remain mandatory",
    )
    parser.add_argument(
        "--base-image",
        default=BASE_IMAGE,
        help=(
            "Python container reference; an alternate registry is recorded explicitly and is not "
            "independently authenticated by this project"
        ),
    )
    parser.add_argument(
        "--platform",
        choices=("linux/amd64", "linux/arm64"),
        help="Docker build/test platform for functional coverage, not native timing validation",
    )
    parser.add_argument(
        "--skip-docker-pull",
        action="store_true",
        help=(
            "Docker Hub mode diagnostic only: use the prepared local base image; its actual repo "
            "digest is still required and later network errors are not suppressed"
        ),
    )
    parser.add_argument(
        "--source-tarball",
        type=Path,
        help="explicit fallback: build CPython 3.14.8 from this local source tarball",
    )
    parser.add_argument(
        "--source-sha256",
        help="expected tarball SHA256; hash checking is not independent signature verification",
    )
    parser.add_argument(
        "--source-base-image",
        default=SOURCE_BASE_IMAGE,
        help=(
            "source build base; an alternate registry/reference requires --source-base-digest "
            "and is not independently authenticated by this project"
        ),
    )
    parser.add_argument(
        "--source-base-digest",
        help="required alternate source base manifest digest: sha256:<64 lowercase hex characters>",
    )
    parser.add_argument(
        "--free-threaded",
        action="store_true",
        help="explicit source mode only: configure CPython with --disable-gil",
    )
    arguments = parser.parse_args(argv)
    if (arguments.source_tarball is None) != (arguments.source_sha256 is None):
        parser.error("--source-tarball and --source-sha256 must be used together")
    if arguments.free_threaded and arguments.source_tarball is None:
        parser.error("--free-threaded requires an explicit source tarball and SHA256")
    if arguments.source_tarball is None and arguments.source_base_image != SOURCE_BASE_IMAGE:
        parser.error("--source-base-image requires --source-tarball")
    if arguments.source_base_image == SOURCE_BASE_IMAGE and arguments.source_base_digest is not None:
        parser.error("--source-base-digest requires an alternate source base image")
    if arguments.source_base_image != SOURCE_BASE_IMAGE and arguments.source_base_digest is None:
        parser.error("--source-base-image requires --source-base-digest")
    if arguments.source_base_image != SOURCE_BASE_IMAGE and arguments.skip_docker_pull:
        parser.error("--skip-docker-pull cannot be used with an alternate source base")
    if arguments.source_tarball is not None and arguments.base_image != BASE_IMAGE:
        parser.error("--base-image cannot be used with --source-tarball")
    if arguments.source_tarball is not None and arguments.platform not in (None, "linux/amd64"):
        parser.error("--platform with the source fallback is limited to linux/amd64")
    return arguments


def main(argv: Sequence[str] | None = None) -> int:
    arguments = parse_arguments(argv)
    output_root = arguments.output_root.expanduser().resolve()
    output_root.mkdir(parents=True, exist_ok=True)
    summary: dict[str, Any] = {
        "schema_version": 1,
        "kind": "cpython-3.14-linux-native-build-baseline",
        "status": "running",
        "scope": {
            "build_only": True,
            "release_checks": "not_run",
            "security_certification": False,
            "description": "Compiler/build/test/self-test baseline only; not a complete security release.",
        },
        "mode": (
            "cpython-source-free-threaded"
            if arguments.free_threaded
            else (
                "cpython-source-fallback"
                if arguments.source_tarball is not None
                else (
                    "docker-hub-official-python"
                    if arguments.base_image == BASE_IMAGE
                    else "explicit-python-container-registry"
                )
            )
        ),
        "base_image": arguments.base_image,
        "requested_platform": arguments.platform or "host-default",
        "skip_docker_pull": arguments.skip_docker_pull,
        "started_at": utc_now(),
        "root": str(ROOT),
        "output_root": str(output_root),
    }
    if arguments.free_threaded:
        summary["scope"].update({
            "free_threaded": True,
            "configure_flags": "--disable-gil",
        })
    summary_path = output_root / "summary.json"
    atomic_write_json(summary_path, summary)
    runner = CommandRunner(output_root, timeout=arguments.command_timeout)
    summary["commands"] = runner.records
    try:
        summary.update(
            run_baseline(
                runner,
                arguments.skip_docker_pull,
                source_tarball=arguments.source_tarball,
                source_sha256=arguments.source_sha256,
                base_image=arguments.base_image,
                platform=arguments.platform,
                free_threaded=arguments.free_threaded,
                source_base_image=arguments.source_base_image,
                source_base_digest=arguments.source_base_digest,
            )
        )
        summary["status"] = "passed"
        summary["finished_at"] = utc_now()
        atomic_write_json(summary_path, summary)
    except Exception as exception:
        summary["status"] = "failed"
        summary["error"] = str(exception)
        summary["finished_at"] = utc_now()
        try:
            atomic_write_json(summary_path, summary)
        except Exception as summary_exception:
            print(
                f"[linux-baseline] failed: {exception}; also could not write summary: {summary_exception}",
                file=sys.stderr,
            )
            return 1
        print(f"[linux-baseline] failed: {exception}", file=sys.stderr)
        print(f"[linux-baseline] failure summary: {summary_path}", file=sys.stderr)
        return 1
    print(f"[linux-baseline] passed; summary: {summary_path}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
