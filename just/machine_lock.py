# /// script
# requires-python = ">=3.10"
# dependencies = []
# ///
"""A lock shared by every worktree of the clone: `with machine_lock("extract"):`
lets one holder run at a time and makes the others wait, saying so.

The lock file is `<git-common-dir>/verin-<name>.lock` (outside every
worktree, never committed). It is an OS file lock (`fcntl.flock`, or
`msvcrt.locking` on Windows), so it is released when the holder exits, even
if it crashes.
"""

import os
import subprocess
import sys
import time
from contextlib import contextmanager
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def _lock_path(name: str) -> Path:
    try:
        common = subprocess.run(
            ["git", "rev-parse", "--path-format=absolute", "--git-common-dir"],
            cwd=ROOT, check=True, capture_output=True, text=True,
        ).stdout.strip()
        return Path(common) / f"cedar-{name}.lock"
    except (OSError, subprocess.CalledProcessError):
        return ROOT / "target" / f"cedar-{name}.lock"


if os.name == "nt":
    import msvcrt

    def _try(file) -> bool:
        try:
            file.seek(0)
            msvcrt.locking(file.fileno(), msvcrt.LK_NBLCK, 1)
            return True
        except OSError:
            return False

    def _release(file) -> None:
        file.seek(0)
        msvcrt.locking(file.fileno(), msvcrt.LK_UNLCK, 1)

else:
    import fcntl

    def _try(file) -> bool:
        try:
            fcntl.flock(file.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
            return True
        except BlockingIOError:
            return False

    def _release(file) -> None:
        fcntl.flock(file.fileno(), fcntl.LOCK_UN)


@contextmanager
def machine_lock(name: str, *, queued: bool = False, deadline: float | None = None):
    path = _lock_path(name)
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "a+") as file:
        if not _try(file):
            print(f"waiting for another {name} run on this machine ({path}) ...",
                  file=sys.stderr, flush=True)
            if queued and deadline is None and os.name != "nt":
                # Let the OS wake waiters as soon as the lock is released,
                # rather than racing a benchmark that immediately takes it again.
                fcntl.flock(file.fileno(), fcntl.LOCK_EX)
            else:
                while True:
                    remaining = 1 if deadline is None else deadline - time.monotonic()
                    if remaining <= 0:
                        raise TimeoutError(f'timed out waiting for the {name} lock')
                    if _try(file):
                        break
                    time.sleep(min(1, remaining))
        try:
            yield
        finally:
            _release(file)


def held_elsewhere(name: str) -> bool:
    """Whether another process holds the lock now (a snapshot, for notes)."""
    path = _lock_path(name)
    if not path.exists():
        return False
    with open(path, "a+") as file:
        if _try(file):
            _release(file)
            return False
        return True
