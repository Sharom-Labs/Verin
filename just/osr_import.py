# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Import certified OSR v1 rules from a local, clean source.

    osr_import.py CLONE [--check]                         Integration (default)
    osr_import.py CLONE --ruleset trigonometry [--check]
    osr_import.py CLONE --ruleset algebra [--check]
    osr_import.py CHECKOUT --export DIR [--check]         Integration from OSR-Lean

CLONE is a rule-set repository with `v1/<ruleset>.osr.json`. With --export,
CHECKOUT is an OSR-Lean checkout and DIR holds what `just export` wrote there
at its clean HEAD: `integration.osr.json` and the records of the
`fractional_powers/1` extension, `integration.fractional_powers.json`.

The pin includes the commit and JSON digests. No network; see crates/osr/data/NOTICE.md.
"""

import argparse
import hashlib
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EXPORT_REPOSITORY = "Sharom-Labs/OSR-Lean"
# The sources `just export` reads in an OSR-Lean checkout.
EXPORT_SOURCES = ("OSR", "OSR.lean", "scripts", "lakefile.lean", "lakefile.toml",
                  "lake-manifest.json", "lean-toolchain")


def git(clone: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(clone), *args],
                          check=True, capture_output=True, text=True).stdout.strip()


def convert(command: str, inputs: list[Path], header: list[str]) -> str:
    """Run `verin-osr-rules COMMAND INPUTS... OUTPUT HEADER...`; return OUTPUT's text."""
    with tempfile.TemporaryDirectory() as scratch:
        written = Path(scratch) / "converted.txt"
        subprocess.run(
            ["cargo", "run", "--release", "--quiet", "--package", "verin-osr",
             "--bin", "verin-osr-rules", "--", command, *map(str, inputs), str(written), *header],
            check=True, cwd=ROOT,
        )
        return written.read_text(encoding="utf-8")


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("clone", type=Path)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--ruleset", choices=("integration", "trigonometry", "algebra"),
                        default="integration")
    parser.add_argument("--export", type=Path,
                        help="an OSR-Lean export directory (integration only)")
    args = parser.parse_args()
    clone = args.clone.resolve()
    name = args.ruleset
    data = ROOT / "crates" / "osr" / "data" / name
    commit = git(clone, "rev-parse", "HEAD")
    license_line = "license=MIT (crates/osr/data/NOTICE.md)"
    outputs: dict[Path, str] = {}
    if args.export is not None:
        if name != "integration":
            print("osr-import: --export is for the integration rules")
            return 2
        export = args.export.resolve()
        if git(clone, "status", "--porcelain", "--", *EXPORT_SOURCES):
            print("osr-import: the OSR-Lean checkout has local changes; export a clean commit")
            return 2
        rules = export / "integration.osr.json"
        extension = export / "integration.fractional_powers.json"
        for path in (rules, extension):
            if not path.is_file():
                print(f"osr-import: {path} not found")
                return 2
        pin = [f"repository={EXPORT_REPOSITORY}", f"commit={commit}"]
        outputs[data / "integration.osr.txt"] = convert(
            "import", [rules],
            [*pin, "path=generated/integration.osr.json",
             f"file_sha256={sha256(rules)}", license_line],
        )
        outputs[data / "integration.fractional_powers.txt"] = convert(
            "import-extension", [extension, rules],
            [*pin, "path=generated/integration.fractional_powers.json",
             f"file_sha256={sha256(extension)}", f"rules_file_sha256={sha256(rules)}",
             license_line],
        )
    else:
        source_path = Path("v1") / f"{name}.osr.json"
        source = clone / source_path
        if not source.is_file():
            print(f"osr-import: {source} not found")
            return 2
        if git(clone, "status", "--porcelain", "--", str(source_path)):
            print(f"osr-import: {source_path} has local changes in the clone; pin a clean commit")
            return 2
        outputs[data / f"{name}.osr.txt"] = convert(
            "import", [source],
            [f"repository=OpenSymbolicRules/{name.title()}", f"commit={commit}",
             f"path={source_path.as_posix()}", f"file_sha256={sha256(source)}", license_line],
        )
    if args.check:
        stale = [p for p, text in outputs.items()
                 if not p.is_file() or p.read_text(encoding="utf-8") != text]
        for path in stale:
            print(f"osr-import: {path.relative_to(ROOT)} differs from the source; "
                  "run `just osr-import`")
        if stale:
            return 1
        print("osr-import: the pinned data matches the source")
        return 0
    for path, text in outputs.items():
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8", newline="\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
