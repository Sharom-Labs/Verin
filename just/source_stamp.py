# /// script
# requires-python = ">=3.11"
# ///
"""Prints the source stamp: a hash of every tracked or new (not ignored)
file that can change the engine's results.

Builds that keep a disk cache compile it in (`VERIN_PYTHON_SOURCE_STAMP`
in the Python extension, or `VERIN_SOURCE_STAMP` in the Rust library), so
identical sources share cached results and any edit starts afresh. See
`crates/storage/src/identity.rs`.
"""

import hashlib
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
INPUTS = ("crates", "lean", "Cargo.toml", "Cargo.lock")


def source_stamp() -> str:
    listed = subprocess.run(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", *INPUTS],
        check=True,
        capture_output=True,
        cwd=ROOT,
    ).stdout
    digest = hashlib.sha256()
    for name in sorted(set(listed.split(b"\0")) - {b""}):
        path = ROOT / name.decode()
        if not path.is_file():
            continue  # deleted but still in the index
        digest.update(len(name).to_bytes(8, "little") + name)
        content = path.read_bytes()
        digest.update(len(content).to_bytes(8, "little") + content)
    return digest.hexdigest()[:32]


if __name__ == "__main__":
    print(source_stamp())
