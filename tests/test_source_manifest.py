import hashlib
import io
import tarfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from analysis.source_manifest import _external_tool_policy, _external_tool_run, _git_blobs, _platform_document, build_manifest, hash_tree


class SourceManifestTests(unittest.TestCase):
    def test_tree_hash_binds_names_content_and_order(self):
        files = {"b.py": b"second", "a.py": b"first"}
        self.assertEqual(hash_tree(files), hash_tree(dict(reversed(list(files.items())))))
        self.assertNotEqual(hash_tree(files), hash_tree({"a.py": b"first", "b.py": b"changed"}))
        self.assertNotEqual(hash_tree(files), hash_tree({"a.py": b"first", "c.py": b"second"}))

    def test_manifest_has_required_provenance(self):
        result = build_manifest()
        self.assertEqual(result["schema"], "vcb-local-assessment-source-manifest-v1")
        self.assertTrue(result["estimator"]["commit_matches"])
        self.assertTrue(result["estimator"]["content_clean"])
        self.assertTrue(result["estimator"]["normalized_python_source_matches_commit"])
        self.assertIn("worktree_status", result["estimator"])
        self.assertIn("worktree_clean", result["estimator"])
        self.assertEqual(result["file_count"], len(result["files"]))
        self.assertIn("src/vcb_kem/_bch_native.c", result["files"])
        self.assertIn("scripts/build_native.py", result["files"])
        self.assertIn("analysis/bch_native_timing.py", result["files"])
        self.assertIn("analysis/results/side-channel-contract.json", result["files"])
        self.assertIn("analysis/results/pure-public-v5-path-contract.json", result["files"])
        for prefix in ("", "linux-gcc/", "linux-clang/"):
            for extension in ("json", "csv"):
                self.assertIn(f"analysis/results/{prefix}pure-public-v5-paths.{extension}", result["files"])
            for family in ("pke", "bch"):
                for extension in ("csv", "json"):
                    name = f"analysis/results/{prefix}{family}-native-timing.{extension}"
                    self.assertIn(name, result["files"])
        self.assertIn("scripts/linux-314-source.Dockerfile", result["files"])
        self.assertIn(".github/workflows/native-linux.yml", result["files"])
        self.assertIn(".github/workflows/native-macos.yml", result["files"])
        self.assertIn(".dockerignore", result["files"])
        for name, record in result["files"].items():
            with self.subTest(path=name):
                self.assertFalse(name.startswith((".cache/", ".venv/")))
                self.assertEqual(record["bytes"] >= 0, True)
                self.assertEqual(len(record["sha256"]), 64)
                self.assertNotEqual(record["sha256"], hashlib.sha256(b"").hexdigest())

    def test_external_tool_isolation_is_scoped_to_libasan(self):
        with (
            patch("analysis.source_manifest.os.environ", {"LD_PRELOAD": "/usr/lib/aarch64-linux-gnu/libasan.so", "KEEP": "value"}),
            patch("analysis.source_manifest.subprocess.run", return_value=SimpleNamespace(stdout=b"ok", returncode=0)) as execute,
        ):
            _external_tool_run(["git", "--version"], check=True, capture_output=True)
            kwargs = execute.call_args.kwargs
            self.assertEqual(kwargs["env"], {"KEEP": "value"})
            self.assertIsNone(kwargs["preexec_fn"]())
            self.assertTrue(kwargs["check"])
            self.assertTrue(kwargs["capture_output"])
            self.assertTrue(_external_tool_policy()["preexec_fn_used"])
        with (
            patch("analysis.source_manifest.os.environ", {"LD_PRELOAD": "/opt/custom.so"}),
            patch("analysis.source_manifest.subprocess.run", return_value=SimpleNamespace(stdout=b"ok", returncode=0)) as execute,
        ):
            _external_tool_run(["git", "--version"])
            kwargs = execute.call_args.kwargs
            self.assertEqual(kwargs["env"]["LD_PRELOAD"], "/opt/custom.so")
            self.assertNotIn("preexec_fn", kwargs)
            self.assertFalse(_external_tool_policy()["ld_preload_removed"])
        with (
            patch("analysis.source_manifest.os.environ", {"LD_PRELOAD": "/usr/lib/aarch64-linux-gnu/libasan.so"}),
            patch("analysis.source_manifest.subprocess.run") as execute,
        ):
            with self.assertRaises(ValueError):
                _external_tool_run(["git", "--version"], preexec_fn=lambda: None)
            execute.assert_not_called()

    def test_git_blobs_preserve_binary_content_and_reject_bad_frames(self):
        buffer = io.BytesIO()
        with tarfile.open(fileobj=buffer, mode="w") as archive:
            for name, content in (
                ("estimator/a.py", b"\x00\xff\n"),
                ("estimator/b.py", b"\r\n"),
            ):
                member = tarfile.TarInfo(name)
                member.size = len(content)
                archive.addfile(member, io.BytesIO(content))
        payload = buffer.getvalue()
        objects = ["HEAD:estimator/a.py", "HEAD:estimator/b.py"]
        with patch("analysis.source_manifest._external_tool_run", return_value=SimpleNamespace(stdout=payload)) as execute:
            result = _git_blobs(objects)
        self.assertEqual(result, {
            "HEAD:estimator/a.py": b"\x00\xff\n",
            "HEAD:estimator/b.py": b"\r\n",
        })
        self.assertEqual(execute.call_args.args[0][-4:], ["archive", "--format=tar", "HEAD", "estimator"])
        self.assertNotIn("input", execute.call_args.kwargs)
        self.assertTrue(execute.call_args.kwargs["check"])
        self.assertTrue(execute.call_args.kwargs["capture_output"])
        with patch("analysis.source_manifest._external_tool_run", return_value=SimpleNamespace(stdout=b"not a tar archive")):
            with self.assertRaises(RuntimeError):
                _git_blobs(objects)
        with patch("analysis.source_manifest._external_tool_run", return_value=SimpleNamespace(stdout=payload)):
            with self.assertRaises(RuntimeError):
                _git_blobs(["HEAD:estimator/missing.py"])
        with patch("analysis.source_manifest._external_tool_run") as execute:
            self.assertEqual(_git_blobs([]), {})
            execute.assert_not_called()

    def test_platform_metadata_avoids_preloaded_external_calls(self):
        with (
            patch("analysis.platform_metadata.sys.platform", "linux"),
            patch("analysis.source_manifest.os.environ", {"LD_PRELOAD": "/usr/lib/aarch64-linux-gnu/libasan.so"}),
            patch("analysis.source_manifest.os.uname", create=True, return_value=("Linux", "node", "kernel", "version", "aarch64")),
            patch("analysis.source_manifest.os.confstr", create=True, return_value="glibc 2.41"),
            patch("analysis.platform_metadata.platform.platform", side_effect=AssertionError("external platform call")),
        ):
            self.assertEqual(_platform_document(), "Linux-kernel-aarch64-with-glibc2.41")
        with (
            patch("analysis.platform_metadata.sys.platform", "linux"),
            patch("analysis.source_manifest.os.environ", {"LD_PRELOAD": "/usr/lib/aarch64-linux-gnu/libasan.so"}),
            patch("analysis.source_manifest.os.uname", create=True, return_value=("Linux", "node", "kernel", "version", "aarch64")),
            patch("analysis.source_manifest.os.confstr", create=True, side_effect=ValueError("unsupported")),
            patch("analysis.platform_metadata.platform.platform", side_effect=AssertionError("external platform call")),
        ):
            self.assertEqual(_platform_document(), "Linux-kernel-aarch64-with-unknown-libc")
        with (
            patch("analysis.source_manifest.os.environ", {}),
            patch("analysis.platform_metadata.platform.platform", return_value="fixture-platform"),
        ):
            self.assertEqual(_platform_document(), "fixture-platform")

    def test_crlf_is_normalized_without_hiding_source_changes(self):
        def git(*arguments):
            if arguments[0] == "rev-parse":
                return b"f31b86fe490ab11abb4a69efa13007583791e10a\n"
            if arguments[0] == "ls-tree":
                return b"estimator/one.py\n"
            if arguments[0] == "ls-files":
                return b""
            if arguments[0] == "status":
                return b" M estimator/one.py\n"
            raise AssertionError(arguments)

        with (
            patch("analysis.source_manifest.project_files", return_value={"a.py": b"source"}),
            patch("analysis.source_manifest.estimator_files", return_value={"one.py": b"first\r\nsecond\r\n"}),
            patch("analysis.source_manifest.git", side_effect=git),
            patch("analysis.source_manifest._git_blobs", return_value={"HEAD:estimator/one.py": b"first\nsecond\n"}),
            patch("analysis.source_manifest.subprocess.run", return_value=SimpleNamespace(returncode=0)),
        ):
            result = build_manifest()
        self.assertTrue(result["estimator"]["content_clean"])
        self.assertFalse(result["estimator"]["worktree_clean"])
        self.assertEqual(
            result["estimator"]["python_source_normalized_aggregate_sha256"],
            hash_tree({"one.py": b"first\nsecond\n"}),
        )

        with (
            patch("analysis.source_manifest.project_files", return_value={"a.py": b"source"}),
            patch("analysis.source_manifest.estimator_files", return_value={"one.py": b"first\r\nchanged\r\n"}),
            patch("analysis.source_manifest.git", side_effect=git),
            patch("analysis.source_manifest._git_blobs", return_value={"HEAD:estimator/one.py": b"first\nsecond\n"}),
            patch("analysis.source_manifest.subprocess.run", return_value=SimpleNamespace(returncode=1)),
        ):
            result = build_manifest()
        self.assertFalse(result["estimator"]["content_clean"])
        self.assertFalse(result["estimator"]["normalized_python_source_matches_commit"])


if __name__ == "__main__":
    unittest.main()
