# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Writes crates/osr/data/integration/integration.osr.txt: the Rubi rules
of a local OpenSymbolicRules/Integration clone (v1/integration.osr.json)
that are certified in some domain, in Cedar's compact form, pinned by the
clone's commit and the source file's SHA-256. No network: the clone must
already be on disk.

    osr_import.py INTEGRATION_CLONE            rewrite the data file
    osr_import.py INTEGRATION_CLONE --check    fail if the data file differs

The clone is not modified. Third-party notices for the data are in
crates/osr/data/NOTICE.md.
"""

import hashlib
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUTPUT = ROOT / "crates" / "osr" / "data" / "integration" / "integration.osr.txt"
SOURCE = Path("v1") / "integration.osr.json"


def main() -> int:
    arguments = [a for a in sys.argv[1:] if not a.startswith("--")]
    check = "--check" in sys.argv[1:]
    if len(arguments) != 1:
        print(__doc__)
        return 2
    clone = Path(arguments[0]).resolve()
    source = clone / SOURCE
    if not source.is_file():
        print(f"osr-import: {source} not found")
        return 2
    commit = subprocess.run(
        ["git", "-C", str(clone), "rev-parse", "HEAD"],
        check=True, capture_output=True, text=True,
    ).stdout.strip()
    dirty = subprocess.run(
        ["git", "-C", str(clone), "status", "--porcelain", "--", str(SOURCE)],
        check=True, capture_output=True, text=True,
    ).stdout.strip()
    if dirty:
        print(f"osr-import: {SOURCE} has local changes in the clone; pin a clean commit")
        return 2
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    with tempfile.TemporaryDirectory() as scratch:
        written = Path(scratch) / "integration.osr.txt"
        subprocess.run(
            [
                "cargo", "run", "--release", "--quiet", "--package", "cedar-osr",
                "--bin", "osr-rules", "--", "import", str(source), str(written),
                "repository=OpenSymbolicRules/Integration",
                f"commit={commit}",
                f"path={SOURCE.as_posix()}",
                f"file_sha256={digest}",
                "license=MIT (crates/osr/data/NOTICE.md)",
            ],
            check=True, cwd=ROOT,
        )
        text = written.read_text(encoding="utf-8")
    if check:
        if OUTPUT.read_text(encoding="utf-8") != text:
            print("osr-import: the pinned data differs from the clone; run `just osr-import`")
            return 1
        print("osr-import: the pinned data matches the clone")
        return 0
    OUTPUT.write_text(text, encoding="utf-8", newline="\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
