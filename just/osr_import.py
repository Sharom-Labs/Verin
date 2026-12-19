# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Import certified OSR v1 rules from a local, clean source clone.

    osr_import.py CLONE [--check]                         Integration (default)
    osr_import.py CLONE --ruleset trigonometry [--check]
    osr_import.py CLONE --ruleset algebra [--check]

The pin includes the commit and JSON digest. No network; see crates/osr/data/NOTICE.md.
"""

import argparse
import hashlib
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("clone", type=Path)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--ruleset", choices=("integration", "trigonometry", "algebra"),
                        default="integration")
    args = parser.parse_args()
    clone = args.clone.resolve()
    name = args.ruleset
    output = ROOT / "crates" / "osr" / "data" / name / f"{name}.osr.txt"
    source_path = Path("v1") / f"{name}.osr.json"
    source = clone / source_path
    if not source.is_file():
        print(f"osr-import: {source} not found")
        return 2
    commit = subprocess.run(
        ["git", "-C", str(clone), "rev-parse", "HEAD"],
        check=True, capture_output=True, text=True,
    ).stdout.strip()
    dirty = subprocess.run(
        ["git", "-C", str(clone), "status", "--porcelain", "--", str(source_path)],
        check=True, capture_output=True, text=True,
    ).stdout.strip()
    if dirty:
        print(f"osr-import: {source_path} has local changes in the clone; pin a clean commit")
        return 2
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    with tempfile.TemporaryDirectory() as scratch:
        written = Path(scratch) / output.name
        subprocess.run(
            [
                "cargo", "run", "--release", "--quiet", "--package", "verin-osr",
                "--bin", "osr-rules", "--", "import", str(source), str(written),
                f"repository=OpenSymbolicRules/{name.title()}",
                f"commit={commit}",
                f"path={source_path.as_posix()}",
                f"file_sha256={digest}",
                "license=MIT (crates/osr/data/NOTICE.md)",
            ],
            check=True, cwd=ROOT,
        )
        text = written.read_text(encoding="utf-8")
    if args.check:
        if output.read_text(encoding="utf-8") != text:
            print("osr-import: the pinned data differs from the clone; run `just osr-import`")
            return 1
        print("osr-import: the pinned data matches the clone")
        return 0
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(text, encoding="utf-8", newline="\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
