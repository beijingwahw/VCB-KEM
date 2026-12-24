from collections import namedtuple
import unittest
from unittest.mock import patch

from analysis.platform_metadata import platform_document, processor_document

UNAME = namedtuple("Uname", "sysname nodename release version machine")(
    "Linux", "node", "kernel", "version", "aarch64"
)


class PlatformMetadataTests(unittest.TestCase):
    def test_libasan_metadata_uses_direct_queries(self):
        with (
            patch("analysis.platform_metadata.sys.platform", "linux"),
            patch("analysis.platform_metadata.os.environ", {"LD_PRELOAD": "/usr/lib/aarch64-linux-gnu/libasan.so"}),
            patch("analysis.platform_metadata.os.uname", create=True, return_value=UNAME),
            patch("analysis.platform_metadata.os.confstr", create=True, return_value="glibc 2.41"),
            patch("analysis.platform_metadata.platform.platform", side_effect=AssertionError("external platform call")),
            patch("analysis.platform_metadata.platform.processor", side_effect=AssertionError("external processor call")),
        ):
            self.assertEqual(platform_document(), "Linux-kernel-aarch64-with-glibc2.41")
            self.assertEqual(processor_document(), "aarch64")

    def test_metadata_fallbacks_preserve_default_and_mark_unknown_libc(self):
        with (
            patch("analysis.platform_metadata.os.environ", {}),
            patch("analysis.platform_metadata.platform.platform", return_value="fixture-platform"),
            patch("analysis.platform_metadata.platform.processor", return_value="fixture-cpu"),
        ):
            self.assertEqual(platform_document(), "fixture-platform")
            self.assertEqual(processor_document(), "fixture-cpu")
        with (
            patch("analysis.platform_metadata.sys.platform", "linux"),
            patch("analysis.platform_metadata.os.environ", {"LD_PRELOAD": "/usr/lib/aarch64-linux-gnu/libasan.so"}),
            patch("analysis.platform_metadata.os.uname", create=True, return_value=UNAME),
            patch("analysis.platform_metadata.os.confstr", create=True, side_effect=ValueError("unsupported")),
            patch("analysis.platform_metadata.platform.platform", side_effect=AssertionError("external platform call")),
        ):
            self.assertEqual(platform_document(), "Linux-kernel-aarch64-with-unknown-libc")


if __name__ == "__main__":
    unittest.main()
