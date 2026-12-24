from __future__ import annotations

from datetime import datetime, timezone
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import platform
import subprocess
import tarfile

from analysis.platform_metadata import platform_document as _platform_document

ROOT = Path(__file__).resolve().parent.parent
ESTIMATOR = ROOT / ".cache" / "lattice-estimator"
EXPECTED_COMMIT = "f31b86fe490ab11abb4a69efa13007583791e10a"


def hash_tree(files: dict[str, bytes]) -> str:
    digest = hashlib.sha256()
    for name, content in sorted(files.items()):
        digest.update(name.encode("utf-8"))
        digest.update(b"\0")
        digest.update(content)
        digest.update(b"\0")
    return digest.hexdigest()


def project_files() -> dict[str, bytes]:
    paths = []
    for pattern in (
        "src/**/*.py",
        "src/**/*.c",
        "src/**/*.h",
        "analysis/*.py",
        "analysis/*.txt",
        "scripts/*.py",
        "tests/**/*.py",
        "tests/vectors/*.json",
        "docs/*.md",
        "formal/*.lean",
        "formal/lakefile.toml",
        "formal/lean-toolchain",
        "analysis/results/qrom*.json",
        "analysis/results/pure-public*.json",
        "analysis/results/pure-public-v5-paths.csv",
        "analysis/results/linux-*/pure-public-v5-paths.csv",
        "analysis/results/linux-*/pure-public-v5-paths.json",
        "analysis/results/mlwe*.json",
        "analysis/results/xof*.json",
        "analysis/results/pke*.json",
        "analysis/results/*-native-timing.csv",
        "analysis/results/bch-native-timing.json",
        "analysis/results/linux-*/*-native-timing.csv",
        "analysis/results/linux-*/*-native-timing.json",
        "analysis/results/side-channel-contract.json",
        "analysis/results/platform-coverage.json",
        "analysis/results/real-sampler-crosscheck.json",
        "analysis/results/*.md",
        "analysis/results/correctness-v04.json",
        "analysis/results/acvp.json",
        "analysis/results/kem-v04-*.json",
        "scripts/*.Dockerfile",
        ".github/workflows/*.yml",
    ):
        paths.extend(ROOT.glob(pattern))
    paths.append(ROOT / "README.md")
    paths.append(ROOT / ".dockerignore")
    return {path.relative_to(ROOT).as_posix(): path.read_bytes() for path in sorted(set(paths))}


def estimator_files() -> dict[str, bytes]:
    return {
        path.name: path.read_bytes()
        for path in sorted((ESTIMATOR / "estimator").glob("*.py"))
    }


def _git_preexec() -> None:
    return None


def _external_tool_run(arguments: list[str], **kwargs):
    environment = dict(kwargs.pop("env", os.environ))
    if "libasan" in environment.get("LD_PRELOAD", ""):
        environment.pop("LD_PRELOAD", None)
        if "preexec_fn" in kwargs and kwargs["preexec_fn"] is not _git_preexec:
            raise ValueError("custom preexec_fn cannot be combined with libasan subprocess isolation")
        kwargs["preexec_fn"] = _git_preexec
    kwargs["env"] = environment
    return subprocess.run(arguments, **kwargs)


def _external_tool_policy() -> dict[str, object]:
    isolated = "libasan" in os.environ.get("LD_PRELOAD", "")
    return {
        "ld_preload_removed": isolated,
        "preexec_fn_used": isolated,
        "scope": "single-threaded provenance commands; not sanitized KEM code",
        "blob_fetch": "single git archive --format=tar stream",
        "metadata_source": "os.uname/os.confstr for libasan; platform.platform otherwise",
    }


def git(*arguments: str) -> bytes:
    return _external_tool_run(
        ["git", "-C", str(ESTIMATOR), *arguments],
        check=True, capture_output=True,
    ).stdout


def _git_blobs(objects: list[str]) -> dict[str, bytes]:
    if not objects:
        return {}
    if any(not isinstance(name, str) or not name.startswith("HEAD:") or "\n" in name or "\r" in name for name in objects):
        raise ValueError("invalid Git object name")
    if len(set(objects)) != len(objects):
        raise ValueError("duplicate Git object name")
    result = _external_tool_run(
        ["git", "-C", str(ESTIMATOR), "archive", "--format=tar", "HEAD", "estimator"],
        check=True,
        capture_output=True,
    )
    documents = {}
    try:
        with tarfile.open(fileobj=io.BytesIO(result.stdout), mode="r:") as archive:
            members = {}
            for member in archive.getmembers():
                if member.name in members:
                    raise RuntimeError("duplicate Git archive member")
                members[member.name] = member
            for object_name in objects:
                member_name = object_name.removeprefix("HEAD:")
                path = PurePosixPath(member_name)
                if not member_name.startswith("estimator/") or path.is_absolute() or ".." in path.parts:
                    raise RuntimeError("unsafe Git archive member")
                member = members.get(member_name)
                if member is None or not member.isreg() or type(member.size) is not int or member.size < 0:
                    raise RuntimeError(f"missing or invalid Git archive member: {object_name}")
                stream = archive.extractfile(member)
                if stream is None:
                    raise RuntimeError(f"unreadable Git archive member: {object_name}")
                content = stream.read()
                if len(content) != member.size:
                    raise RuntimeError(f"truncated Git archive member: {object_name}")
                documents[object_name] = content
    except tarfile.TarError as error:
        raise RuntimeError("invalid Git archive") from error
    return documents


def estimator_source_comparison() -> tuple[dict[str, bytes], bool]:
    actual = estimator_files()
    names = {
        Path(name).name
        for name in git("ls-tree", "-r", "--name-only", "HEAD", "estimator").decode().splitlines()
        if name.endswith(".py")
    }
    objects = [f"HEAD:estimator/{name}" for name in sorted(names)]
    expected = {
        name.rsplit("/", 1)[-1]: content.replace(b"\r\n", b"\n")
        for name, content in _git_blobs(objects).items()
    }
    normalized = {name: content.replace(b"\r\n", b"\n") for name, content in actual.items()}
    return normalized, normalized == expected


def build_manifest() -> dict[str, object]:
    files = project_files()
    commit = git("rev-parse", "HEAD").decode().strip()
    status = git("status", "--porcelain=v1").decode()
    untracked = git("ls-files", "--others", "--exclude-standard").decode().splitlines()
    difference = _external_tool_run(
        ["git", "-C", str(ESTIMATOR), "diff", "--ignore-cr-at-eol", "--exit-code", "--"],
        capture_output=True,
    )
    if difference.returncode not in (0, 1):
        raise RuntimeError(difference.stderr.decode(errors="replace"))
    normalized_source, source_matches_commit = estimator_source_comparison()
    content_clean = difference.returncode == 0 and not untracked and source_matches_commit
    fetch_path = ROOT / ".cache" / "sage-image-fetch.json"
    image = json.loads(fetch_path.read_text(encoding="utf-8")) if fetch_path.exists() else {"status": "not yet fetched"}
    return {
        "schema": "vcb-local-assessment-source-manifest-v1",
        "scope": "Local technical assessment only; not an independent production audit.",
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "python": platform.python_version(),
        "platform": _platform_document(),
        "file_count": len(files),
        "files": {
            name: {"bytes": len(content), "sha256": hashlib.sha256(content).hexdigest()}
            for name, content in sorted(files.items())
        },
        "aggregate_sha256": hash_tree(files),
        "estimator": {
            "repository": "https://github.com/malb/lattice-estimator",
            "external_tool_policy": _external_tool_policy(),
            "expected_commit": EXPECTED_COMMIT,
            "actual_commit": commit,
            "commit_matches": commit == EXPECTED_COMMIT,
            "worktree_status": status,
            "worktree_clean": not status,
            "content_clean": content_clean,
            "tracked_content_diff_returncode": difference.returncode,
            "untracked_files": untracked,
            "normalized_python_source_matches_commit": source_matches_commit,
            "content_comparison": "Only CR at EOL is normalized for tracked-text comparison; untracked non-ignored files are rejected and every Python filename and normalized byte sequence is compared with its HEAD blob. Raw Git status and raw byte hashes are preserved.",
            "python_source_aggregate_sha256": hash_tree(estimator_files()),
            "python_source_normalized_aggregate_sha256": hash_tree(normalized_source),
        },
        "sage_image": image,
    }


def main() -> None:
    result = build_manifest()
    target = ROOT / "analysis" / "results" / "source-manifest.json"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps({
        "file_count": result["file_count"],
        "aggregate_sha256": result["aggregate_sha256"],
        "estimator": result["estimator"],
    }, indent=2))


if __name__ == "__main__":
    main()
