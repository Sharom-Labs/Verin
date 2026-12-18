# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Run the slow checks on a single, local snapshot of main, without networking."""

import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib
import xml.etree.ElementTree as xml
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path

from extract_cache import EXTRACTIONS
from lean_environment import lean_build_lock
from machine_lock import machine_lock

ROOT = Path(__file__).resolve().parent.parent
REPLAY_CRATES = ("verin-lean", "verin-checking")


def environment(worktree: Path) -> dict[str, str]:
    env = dict(os.environ)
    for name in (
        "CARGO_TARGET_DIR", "CARGO_BUILD_TARGET_DIR", "ELAN_TOOLCHAIN", "RUSTUP_TOOLCHAIN",
        "LEAN_PATH", "LEAN_SRC_PATH", "VERIN_OSR_LEAN", "VIRTUAL_ENV", "PYTEST_ADDOPTS",
        "GOVERNOR_EXEMPT",
    ):
        env.pop(name, None)
    extra = [worktree.parent.parent / "tools/bin", Path.home() / ".elan/bin"]
    env["PATH"] = os.pathsep.join([*(str(path) for path in extra if path.is_dir()), env.get("PATH", "")])
    return {
        **env,
        "CARGO_NET_OFFLINE": "true",
        "CARGO_TARGET_DIR": str(worktree / "target"),
        "CARGO_BUILD_JOBS": "2",
        "RUST_TEST_THREADS": "1",
        "GIT_ALLOW_PROTOCOL": "file",
        "UV_OFFLINE": "1",
        "LAKE_NO_CACHE": "true",  # no remote prebuilts
        "LAKE_ARTIFACT_CACHE": "false",  # neither read nor write local artifacts
        "LAKE_CACHE_DIR": "",  # no fallback to the system cache
        "LAKE_RESTORE_ARTIFACTS": "false",
        "LEAN_NUM_THREADS": "1",
        "MATHLIB_NO_CACHE_ON_UPDATE": "1",
        "VERIN_CACHE": "off",
        "VERIN_LEAN_PROJECT": str(worktree / "lean"),
    }


def output(command: list[str], where: Path, env: dict[str, str]) -> str:
    result = subprocess.run(command, cwd=where, env=env, capture_output=True, text=True, check=False)
    if result.returncode:
        raise RuntimeError(f"{' '.join(command)} exited {result.returncode}: {result.stderr.strip()}")
    return result.stdout.strip()


def git(where: Path, env: dict[str, str], *arguments: str) -> str:
    return output(["git", *arguments], where, env)


def clean_directory(path: Path) -> None:
    if path.is_symlink() or (path.exists() and not path.is_dir()):
        raise RuntimeError(f"expected a real directory, not a link or file: {path}")


def prepare(root: Path, worktree: Path, packages: Path, commit: str, env: dict[str, str]) -> None:
    clean_directory(worktree)
    if worktree.exists():
        common = ("rev-parse", "--path-format=absolute", "--git-common-dir")
        top = git(worktree, env, "rev-parse", "--show-toplevel")
        if Path(top).resolve() != worktree or git(worktree, env, *common) != git(root, env, *common):
            raise RuntimeError(f"not a worktree of this repository: {worktree}")
        if git(worktree, env, "rev-parse", "--abbrev-ref", "HEAD") != "HEAD":
            raise RuntimeError(f"refusing to switch a worktree on a branch: {worktree}")
        if dirty := git(worktree, env, "status", "--porcelain"):
            raise RuntimeError(f"nightly worktree has local changes:\n{dirty}")
        git(worktree, env, "checkout", "--detach", commit)
    else:
        git(root, env, "worktree", "add", "--detach", str(worktree), commit)
    for path in (worktree / "target", worktree / ".venv", worktree / "lean"):
        clean_directory(path)
    lean = worktree / "lean"
    lake = lean / ".lake"
    clean_directory(lake)
    manifest = json.loads((lean / "lake-manifest.json").read_text(encoding="utf-8"))
    for package in manifest["packages"]:
        path = packages / package["name"]
        if not path.is_dir() or git(path, env, "rev-parse", "HEAD") != package["rev"]:
            raise RuntimeError(f"preinstall the pinned Lean package offline: {path} at {package['rev']}")
    if not (packages / "mathlib/.lake/build").is_dir():
        raise RuntimeError(f"prebuild Mathlib in {packages} before running nightly")
    lake.mkdir(exist_ok=True)
    link = lake / "packages"
    if link.is_symlink() and link.resolve() == packages.resolve():
        pass
    elif link.exists() or link.is_symlink():
        raise RuntimeError(f"{link} must be a directory symlink to {packages}")
    else:
        link.symlink_to(packages, target_is_directory=True)

    lean_pin = (lean / "lean-toolchain").read_text(encoding="utf-8").strip()
    if lean_pin not in output(["elan", "toolchain", "list"], lean, env).splitlines():
        raise RuntimeError(f"preinstall the pinned Lean toolchain offline: {lean_pin}")
    env["ELAN_TOOLCHAIN"] = lean_pin
    rust_pin = tomllib.loads((worktree / "rust-toolchain.toml").read_text(encoding="utf-8"))["toolchain"]["channel"]
    installed = output(["rustup", "toolchain", "list"], worktree, env).splitlines()
    if not any(line.split()[0].startswith(rust_pin + "-") or line.split()[0] == rust_pin for line in installed):
        raise RuntimeError(f"preinstall the pinned Rust toolchain offline: {rust_pin}")

    # Remove only this checkout's build. The pinned dependency packages (and
    # their compiled outputs) are deliberately reused and never cleaned here.
    build = lake / "build"
    clean_directory(build)
    if build.exists():
        shutil.rmtree(build)


def empty_pytest_report(report: Path) -> bool:
    if not report.is_file():
        return False
    suites = list(xml.parse(report).iter("testsuite"))
    return bool(suites) and all(
        all(suite.get(count) == "0" for count in ("tests", "errors", "failures")) for suite in suites
    )


@dataclass
class Step:
    name: str
    status: str
    seconds: float
    detail: str = ""


def record(steps: list[Step], name: str, status: str, started: float, detail: str = "") -> bool:
    seconds = time.monotonic() - started
    print(f"  {name}: {status} ({seconds:.1f}s) {detail}".rstrip(), flush=True)
    steps.append(Step(name, status, seconds, detail))
    return status == "PASS"


def run_step(
    steps: list[Step], name: str, command: list[str], where: Path, env: dict[str, str],
    logs: Path, *, pytest_report: Path | None = None,
) -> bool:
    started = time.monotonic()
    logfile = logs / f"{name}.log"
    print(f"  {name} … ({logfile})", flush=True)
    try:
        with logfile.open("w", encoding="utf-8") as log:
            log.write(f"$ {command!r}\n")
            log.flush()
            options = {"creationflags": subprocess.BELOW_NORMAL_PRIORITY_CLASS} if sys.platform == "win32" else {}
            result = subprocess.run(command, cwd=where, env=env, stdout=log, stderr=subprocess.STDOUT, **options)
        if result.returncode == 0:
            return record(steps, name, "PASS", started)
        if result.returncode == 5 and pytest_report is not None and empty_pytest_report(pytest_report):
            return record(steps, name, "PASS", started, "No Python tests marked slow on this commit.")
        return record(steps, name, "FAIL", started, f"Exit {result.returncode}; see `{logfile}`.")
    except (OSError, xml.ParseError) as error:
        return record(steps, name, "FAIL", started, str(error))


def run_checks(steps: list[Step], worktree: Path, env: dict[str, str], logs: Path) -> None:
    lean = worktree / "lean"
    # Pass paths as argv, not through a variadic recipe's shell interpolation
    # (the checkout path can contain spaces, especially under Windows homes).
    slow = ["cargo", "run", "--quiet", "--package", "verin-test-runner", "--",
            "--tier", "slow", "--workers", "1", "--baselines", "never"]

    def check(name: str, command: list[str], where: Path = worktree, **options) -> bool:
        return run_step(steps, name, command, where, env, logs, **options)

    if check("lean-build-and-audit", ["lake", "--no-cache", "build", "Verin", "Verin.Audit"], lean):
        check("lean-replay", slow + [arg for name in REPLAY_CRATES for arg in ("-p", name)] +
              ["--report", str(logs / "lean-replay.json")])
    else:
        record(steps, "lean-replay", "BLOCKED", time.monotonic(), "Clean Lean build failed.")

    started = time.monotonic()
    try:
        metadata = json.loads(output(["cargo", "metadata", "--offline", "--no-deps", "--format-version", "1"], worktree, env))
        names = sorted(p["name"] for p in metadata["packages"] if p["id"] in metadata["workspace_members"]
                       and p["name"] not in REPLAY_CRATES)
        if not names:
            raise RuntimeError("no non-replay Rust workspace crates found")
    except (OSError, RuntimeError, ValueError) as error:
        record(steps, "rust-slow", "FAIL", started, str(error))
    else:
        check("rust-slow", slow + [arg for name in names for arg in ("-p", name)] +
              ["--report", str(logs / "rust-slow.json")])
    report = logs / "python-slow.xml"
    check("python-slow", ["uv", "run", "--offline", "just/python.py", "test",
                          "-m", "slow", "--junitxml", str(report)], pytest_report=report)
    for name in EXTRACTIONS:
        check(name, ["just", name, "--check"])

    # Reuse the gate's pinned, uncached witness replay against the oracle
    # just built in this worktree, not one installed on PATH.
    if (worktree / "just/angreal.py").is_file():
        if check("oracle-build", ["cargo", "build", "-q", "--bin", "verin-oracle"]):
            check("angreal", [sys.executable, "just/angreal.py", str(worktree / "target/debug")])
        else:
            record(steps, "angreal", "BLOCKED", time.monotonic(), "Local oracle build failed.")
    else:
        record(steps, "angreal", "NOT AVAILABLE", time.monotonic(), "Predates the Angreal gate driver.")


def atomic_write(path: Path, text: str) -> None:
    with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent, delete=False) as stream:
        temporary = Path(stream.name)
        stream.write(text)
    try:
        temporary.replace(path)
    finally:
        temporary.unlink(missing_ok=True)


def report(directory: Path, date: datetime, commit: str, steps: list[Step]) -> bool:
    passed = all(step.status in {"PASS", "NOT AVAILABLE"} for step in steps)
    lines = [
        f"# Verin nightly — {date.date()} (UTC)", "", f"Commit: `{commit}`  ",
        f"Result: **{'PASS' if passed else 'FAIL'}**", "",
        "| Step | Result | Duration | Note |", "| --- | --- | ---: | --- |",
    ]
    for step in steps:
        note = " ".join(step.detail.splitlines()).replace("|", r"\|")
        lines.append(f"| {step.name} | {step.status} | {step.seconds:.2f} s | {note} |")
    text = "\n".join(lines) + "\n"
    atomic_write(directory / f"{date.date()}.md", text)
    atomic_write(directory / "latest.md", text)
    print(f"{'PASS' if passed else 'FAIL'}: {directory / 'latest.md'}", flush=True)
    return passed


def main() -> int:
    if hasattr(os, "nice"):
        os.nice(max(0, 15 - os.nice(0)))
    common = Path(git(ROOT, dict(os.environ), "rev-parse", "--path-format=absolute", "--git-common-dir"))
    home = common.parent.resolve()
    worktree = home / "lean-check-nightly"
    packages = home / "lean-rules/lean/.lake/packages"
    directory = home / "nightly"
    env = environment(worktree)
    with machine_lock("nightly"), machine_lock(lean_build_lock(worktree / "lean")):
        date = datetime.now(timezone.utc)
        directory.mkdir(exist_ok=True)
        steps: list[Step] = []
        started = time.monotonic()
        commit = "unresolved main"
        try:
            commit = git(ROOT, env, "rev-parse", "--verify", "refs/heads/main^{commit}")
            print(f"Nightly on {commit} in {worktree}", flush=True)
            prepare(ROOT, worktree, packages, commit, env)
            logs = worktree / "target/nightly" / date.strftime("%Y%m%dT%H%M%S.%fZ")
            logs.mkdir(parents=True)
            record(steps, "setup", "PASS", started, f"Step logs: `{logs}`.")
            run_checks(steps, worktree, env, logs)
        except (OSError, RuntimeError, ValueError) as error:
            record(steps, "setup" if not steps else "driver", "FAIL", started, str(error))
        return int(not report(directory, date, commit, steps))


if __name__ == "__main__":
    sys.exit(main())
