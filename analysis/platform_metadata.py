"""Collect platform metadata without platform-specific subprocesses under libasan."""

from __future__ import annotations

import os
import platform
import sys


def platform_document() -> str:
    if not sys.platform.startswith("linux") or "libasan" not in os.environ.get("LD_PRELOAD", ""):
        return platform.platform()
    sysname, _, release, _, machine = os.uname()
    try:
        libc = os.confstr("CS_GNU_LIBC_VERSION")
    except (AttributeError, OSError, ValueError, TypeError):
        libc = None
    suffix = libc.replace(" ", "") if libc else "unknown-libc"
    return f"{sysname}-{release}-{machine}-with-{suffix}"


def processor_document() -> str:
    if not sys.platform.startswith("linux") or "libasan" not in os.environ.get("LD_PRELOAD", ""):
        return platform.processor()
    return os.uname().machine
