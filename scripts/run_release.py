"""Run the authenticated current release through its root launcher.

Authenticating a launcher by path does not pin it across process creation; the
launcher path and its parent directories remain an OS/ACL trust boundary.
"""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import subprocess
import sys

try:
    from .release import pointer_path, verify_release
except ImportError:
    from release import pointer_path, verify_release

ROOT = Path(__file__).resolve().parent.parent
TRUST_ANCHOR_VARIABLE = "VCB_RELEASE_TRUST_ANCHOR"


def _child_environment() -> dict[str, str]:
    environment = os.environ.copy()
    trust_anchor = environment.get(TRUST_ANCHOR_VARIABLE)
    if not trust_anchor:
        raise RuntimeError(f"{TRUST_ANCHOR_VARIABLE} must name a trusted release configuration")
    environment[TRUST_ANCHOR_VARIABLE] = str(
        Path(trust_anchor).expanduser().resolve(strict=True)
    )
    return environment


def main() -> None:
    parser = argparse.ArgumentParser(description="Run the verified release for this interpreter")
    parser.add_argument("--output-root", type=Path, default=ROOT / "dist")
    parser.add_argument("--pointer", type=Path)
    parser.add_argument("arguments", nargs=argparse.REMAINDER)
    arguments = parser.parse_args()
    output = arguments.output_root.resolve()
    current_pointer = pointer_path(output)
    pointer = arguments.pointer or current_pointer
    if not pointer.is_absolute():
        pointer = output / pointer
    try:
        environment = _child_environment()
        if pointer.resolve(strict=True) != current_pointer.resolve(strict=True):
            raise RuntimeError("the root launcher can only run the current release pointer")
        verify_release(pointer, output)
    except (OSError, KeyError, ValueError, RuntimeError) as error:
        parser.exit(1, f"release verification failed: {error}\n")
    launcher = output / "vcb-kem.pyz"
    command = [sys.executable, str(launcher), *(arguments.arguments or ["self-test"])]
    raise SystemExit(subprocess.call(command, cwd=ROOT, env=environment))


if __name__ == "__main__":
    main()
