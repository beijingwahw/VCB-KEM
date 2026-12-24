import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from vcb_kem import _trusted_directory as trusted


class PlatformPolicyTests(unittest.TestCase):
    def test_unsupported_platform_fails_closed(self):
        with patch.object(trusted.os, "name", "unsupported"), patch.object(
            trusted.sys, "platform", "unsupported"
        ):
            for operation in (
                trusted.create_trusted_directory,
                trusted.verify_trusted_directory,
                trusted.verify_trusted_file,
            ):
                with self.subTest(operation=operation.__name__):
                    with self.assertRaises(trusted.UnsupportedPlatformError):
                        operation("directory")

    def test_non_linux_posix_fails_closed(self):
        with patch.object(trusted.os, "name", "posix"), patch.object(
            trusted.sys, "platform", "darwin"
        ):
            for operation in (
                trusted.create_trusted_directory,
                trusted.verify_trusted_directory,
                trusted.verify_trusted_file,
            ):
                with self.subTest(operation=operation.__name__):
                    with self.assertRaises(trusted.UnsupportedPlatformError):
                        operation("directory")

    @staticmethod
    def posix_info(mode, uid):
        return os.stat_result((stat.S_IFDIR | mode, 0, 0, 1, uid, 0, 0, 0, 0, 0))

    def check_posix(self, mode, *, uid=1000, current_uid=1000, leaf=True):
        trusted._check_posix_directory(
            self.posix_info(mode, uid),
            Path("directory"),
            current_uid=current_uid,
            leaf=leaf,
        )

    def test_posix_isolated_directory_policy(self):
        self.check_posix(0o700)
        self.check_posix(0o500)
        for mode in (0o720, 0o702, 0o704, 0o770):
            with self.subTest(mode=oct(mode)):
                with self.assertRaisesRegex(trusted.TrustedDirectoryError, "group/other"):
                    self.check_posix(mode)
        with self.assertRaisesRegex(trusted.TrustedDirectoryError, "owner"):
            self.check_posix(0o700, uid=1001)
        with self.assertRaisesRegex(trusted.TrustedDirectoryError, "readable/searchable"):
            self.check_posix(0o600)

    def test_posix_parent_policy(self):
        self.check_posix(0o755, uid=0, leaf=False)
        self.check_posix(0o1777, uid=0, leaf=False)
        for mode in (0o777, 0o775, 0o757):
            with self.subTest(mode=oct(mode)):
                with self.assertRaisesRegex(trusted.TrustedDirectoryError, "replace"):
                    self.check_posix(mode, uid=0, leaf=False)
        with self.assertRaisesRegex(trusted.TrustedDirectoryError, "owner"):
            self.check_posix(0o755, uid=1001, leaf=False)


    def test_posix_trusted_file_policy(self):
        def check(mode=0o600, uid=1000, nlink=1, kind=stat.S_IFREG):
            info = os.stat_result((kind | mode, 0, 0, nlink, uid, 0, 0, 0, 0, 0))
            trusted._check_posix_file(info, Path("anchor"), current_uid=1000)

        check()
        check(0o644)
        for mode in (0o620, 0o602, 0o666):
            with self.subTest(mode=oct(mode)):
                with self.assertRaisesRegex(trusted.TrustedDirectoryError, "modify"):
                    check(mode)
        with self.assertRaisesRegex(trusted.TrustedDirectoryError, "one link"):
            check(nlink=2)
        with self.assertRaisesRegex(trusted.TrustedDirectoryError, "owner"):
            check(uid=1001)
        for kind in (stat.S_IFDIR, stat.S_IFIFO, stat.S_IFLNK):
            with self.subTest(kind=kind):
                with self.assertRaisesRegex(trusted.TrustedDirectoryError, "regular file"):
                    check(kind=kind)


@unittest.skipUnless(os.name == "nt", "Windows security API tests")
class WindowsTrustedDirectoryTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)

    def tearDown(self):
        self.temporary.cleanup()

    def grant(self, path, sid, rights):
        result = subprocess.run(
            ["icacls.exe", str(path), "/grant", f"*{sid}:{rights}"],
            capture_output=True,
            text=True,
            errors="replace",
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def trusted_anchor(self):
        directory = trusted.create_trusted_directory(self.root / "snapshot")
        anchor = directory / "trust-anchor.json"
        anchor.write_bytes(b'{"trusted": true}')
        return anchor

    def test_create_and_verify_current_user_isolated_directory(self):
        path = trusted.create_trusted_directory(self.root / "isolated")
        self.assertTrue(path.is_absolute())
        self.assertEqual(trusted.verify_trusted_directory(path), path)
        (path / "native.dll").write_bytes(b"directory is usable")
        self.assertEqual((path / "native.dll").read_bytes(), b"directory is usable")

    def test_nested_creation_uses_verified_trusted_parent(self):
        parent = trusted.create_trusted_directory(self.root / "parent")
        child = trusted.create_trusted_directory(parent / "child")
        self.assertEqual(trusted.verify_trusted_directory(child), child)

    def test_existing_directory_is_not_silently_reused(self):
        path = trusted.create_trusted_directory(self.root / "isolated")
        with self.assertRaises(trusted.TrustedDirectoryError):
            trusted.create_trusted_directory(path)

    def test_missing_directory_and_regular_file_are_rejected(self):
        with self.assertRaises(trusted.TrustedDirectoryError):
            trusted.verify_trusted_directory(self.root / "missing")
        path = self.root / "file"
        path.write_bytes(b"not a directory")
        with self.assertRaisesRegex(trusted.TrustedDirectoryError, "not a directory"):
            trusted.verify_trusted_directory(path)

    def test_everyone_read_access_on_leaf_is_rejected(self):
        path = trusted.create_trusted_directory(self.root / "isolated")
        self.grant(path, "S-1-1-0", "(OI)(CI)(RX)")
        with self.assertRaisesRegex(trusted.TrustedDirectoryError, "another principal|grants access"):
            trusted.verify_trusted_directory(path)

    def test_everyone_write_access_on_leaf_is_rejected(self):
        path = trusted.create_trusted_directory(self.root / "isolated")
        self.grant(path, "S-1-1-0", "(OI)(CI)(M)")
        with self.assertRaises(trusted.TrustedDirectoryError):
            trusted.verify_trusted_directory(path)

    def test_inherited_leaf_acl_is_rejected(self):
        path = trusted.create_trusted_directory(self.root / "isolated")
        result = subprocess.run(
            ["icacls.exe", str(path), "/inheritance:e"],
            capture_output=True,
            text=True,
            errors="replace",
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        with self.assertRaisesRegex(trusted.TrustedDirectoryError, "inherits|inherited ACE"):
            trusted.verify_trusted_directory(path)

    def test_users_write_access_on_parent_is_rejected(self):
        parent = trusted.create_trusted_directory(self.root / "parent")
        child = trusted.create_trusted_directory(parent / "child")
        self.grant(parent, "S-1-5-32-545", "(M)")
        with self.assertRaisesRegex(trusted.TrustedDirectoryError, "replace path components"):
            trusted.verify_trusted_directory(child)

    def test_reparse_point_is_rejected_without_following_target(self):
        target = self.root / "target"
        target.mkdir()
        link = self.root / "link"
        result = subprocess.run(
            ["cmd.exe", "/c", "mklink", "/J", str(link), str(target)],
            capture_output=True,
            text=True,
            errors="replace",
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        with self.assertRaisesRegex(trusted.TrustedDirectoryError, "reparse points"):
            trusted.verify_trusted_directory(link)

    def test_reparse_point_in_parent_chain_is_rejected(self):
        target = self.root / "target"
        child = target / "child"
        child.mkdir(parents=True)
        link = self.root / "link"
        result = subprocess.run(
            ["cmd.exe", "/c", "mklink", "/J", str(link), str(target)],
            capture_output=True,
            text=True,
            errors="replace",
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        with self.assertRaisesRegex(trusted.TrustedDirectoryError, "reparse points"):
            trusted.verify_trusted_directory(link / "child")

    def test_verify_trusted_file(self):
        anchor = self.trusted_anchor()
        self.assertEqual(trusted.verify_trusted_file(anchor), anchor)

    def test_trusted_file_requires_isolated_parent(self):
        anchor = self.root / "trust-anchor.json"
        anchor.write_bytes(b"anchor")
        self.grant(self.root, "S-1-1-0", "(OI)(CI)(RX)")
        with self.assertRaisesRegex(trusted.TrustedDirectoryError, "isolated directory"):
            trusted.verify_trusted_file(anchor)

    def test_trusted_file_rejects_everyone_write_acl(self):
        anchor = self.trusted_anchor()
        self.grant(anchor, "S-1-1-0", "(M)")
        with self.assertRaisesRegex(trusted.TrustedDirectoryError, "modify trusted file"):
            trusted.verify_trusted_file(anchor)

    def test_trusted_file_rejects_hard_links(self):
        anchor = self.trusted_anchor()
        os.link(anchor, anchor.parent / "second-anchor")
        with self.assertRaisesRegex(trusted.TrustedDirectoryError, "one link"):
            trusted.verify_trusted_file(anchor)

    def test_trusted_file_rejects_directory(self):
        anchor = self.trusted_anchor()
        directory = trusted.create_trusted_directory(anchor.parent / "not-a-file")
        with self.assertRaisesRegex(trusted.TrustedDirectoryError, "regular file"):
            trusted.verify_trusted_file(directory)

    def test_trusted_file_rejects_junction(self):
        anchor = self.trusted_anchor()
        target = self.root / "target"
        target.mkdir()
        link = anchor.parent / "junction"
        result = subprocess.run(
            ["cmd.exe", "/c", "mklink", "/J", str(link), str(target)],
            capture_output=True,
            text=True,
            errors="replace",
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        with self.assertRaisesRegex(trusted.TrustedDirectoryError, "reparse points"):
            trusted.verify_trusted_file(link)

    def test_localappdata_parent_chain_supports_per_user_snapshot(self):
        local_appdata = os.environ.get("LOCALAPPDATA")
        self.assertTrue(local_appdata)
        with tempfile.TemporaryDirectory(prefix="vcb-trusted-", dir=local_appdata) as temporary:
            directory = trusted.create_trusted_directory(Path(temporary) / "snapshot")
            anchor = directory / "trust-anchor.json"
            anchor.write_bytes(b"anchor")
            self.assertEqual(trusted.verify_trusted_file(anchor), anchor)

    def test_unexpected_owner_branch_is_rejected(self):
        path = trusted.create_trusted_directory(self.root / "isolated")
        security = trusted._WindowsSecurity()
        with patch.object(security, "_sid_bytes", return_value=b"different-owner"):
            with self.assertRaisesRegex(trusted.TrustedDirectoryError, "unexpected directory owner"):
                security.verify(path)

    def test_unc_path_is_rejected_before_network_access(self):
        with self.assertRaisesRegex(trusted.TrustedDirectoryError, "local absolute drive"):
            trusted.verify_trusted_directory(r"\\server\share\directory")

    def test_drive_root_cannot_be_created_as_isolated_directory(self):
        with self.assertRaisesRegex(trusted.TrustedDirectoryError, "drive root"):
            trusted.create_trusted_directory(Path(self.root.anchor))


@unittest.skipUnless(
    os.name == "posix" and sys.platform.startswith("linux"), "Linux integration tests"
)
class LinuxTrustedDirectoryTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)

    def tearDown(self):
        self.temporary.cleanup()

    def test_create_verify_and_mode_tampering(self):
        path = trusted.create_trusted_directory(self.root / "isolated")
        self.assertEqual(trusted.verify_trusted_directory(path), path)
        self.assertEqual(stat.S_IMODE(path.stat().st_mode), 0o700)
        path.chmod(0o777)
        with self.assertRaisesRegex(trusted.TrustedDirectoryError, "group/other"):
            trusted.verify_trusted_directory(path)

    def test_symlink_leaf_and_parent_are_rejected(self):
        target = self.root / "target"
        child = target / "child"
        child.mkdir(parents=True)
        leaf_link = self.root / "leaf-link"
        leaf_link.symlink_to(target, target_is_directory=True)
        with self.assertRaises(trusted.TrustedDirectoryError):
            trusted.verify_trusted_directory(leaf_link)
        with self.assertRaises(trusted.TrustedDirectoryError):
            trusted.verify_trusted_directory(leaf_link / "child")


    def test_trusted_file_rejects_hard_links_and_group_write(self):
        directory = trusted.create_trusted_directory(self.root / "snapshot")
        anchor = directory / "anchor"
        anchor.write_bytes(b"anchor")
        self.assertEqual(trusted.verify_trusted_file(anchor), anchor)
        os.link(anchor, directory / "second-anchor")
        with self.assertRaisesRegex(trusted.TrustedDirectoryError, "one link"):
            trusted.verify_trusted_file(anchor)
        (directory / "second-anchor").unlink()
        anchor.chmod(0o620)
        with self.assertRaisesRegex(trusted.TrustedDirectoryError, "modify"):
            trusted.verify_trusted_file(anchor)

    def test_trusted_file_rejects_symlink(self):
        directory = trusted.create_trusted_directory(self.root / "snapshot")
        anchor = directory / "anchor"
        anchor.write_bytes(b"anchor")
        link = directory / "link"
        link.symlink_to(anchor)
        with self.assertRaises(trusted.TrustedDirectoryError):
            trusted.verify_trusted_file(link)


if __name__ == "__main__":
    unittest.main()
