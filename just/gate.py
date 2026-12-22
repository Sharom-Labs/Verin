# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""The merge gate: every check a branch must pass before it lands on main,
in order, stopping at the first failure. Each gate's step times are
appended to this machine's gate history, and the summary compares the
total with the recent median.

    gate.py                      run the gate on the current checkout
    gate.py --merge BRANCH       merge BRANCH first (stops on any conflict); the
                                 checked-out branch advances only if the gate passes
    gate.py --detail             also print the per-step table and recent gates
    gate.py --show [N]           print the last N gates (default 10); run nothing
    gate.py --lean-build DIR     also check out the gated commit in DIR (a clean checkout's
                                 `lean/`) and run `lake build` and the audit there; required
                                 when lean/ or an extraction model changed since the base
    gate.py --jobs N             build jobs and test workers (default 2)
    gate.py --no-skip            run every extraction check, even unchanged ones
    gate.py --restart-baselines  landing on main: this run's test numbers replace
                                 the baselines' samples (after a build profile change)

Landing: `--merge` detaches HEAD at the branch's commit (no file changes),
merges there, and runs the steps. On a pass the branch is moved to the merge
(compare-and-swap, so a branch that moved meanwhile is never overwritten) and
HEAD is reattached; on a failure the branch was never touched and the
checkout returns to it. A conflicted merge stays in place on the detached
HEAD with a note in the worktree's git directory: resolve, commit, and
`just gate` lands it the same way.

Lean: when anything under lean/ (extraction models included) differs from
the base (the branch a landing moves, else the merge base with main), the
gate fails unless `--lean-build` ran the Lean build and its audit. Changes
outside lean/ need no Verin Lean build. Angreal's client test runs in every gate.

An extraction check whose inputs are byte for byte those of an earlier
passing check is skipped (see extract_cache.py). Extractions run one at a
time on the machine (see machine_lock.py).

History: `<git-common-dir>/cedar-gate-history/<machine>.jsonl`, one JSON
object per gate, beside the test runner's baselines: never committed
(timings are machine-specific), shared by every worktree, and kept across
`cargo clean`. See docs/landing.md.
"""

import argparse
import contextlib
import json
import os
import platform
import re
import statistics
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

from extract_cache import EXTRACTIONS, Fingerprints, passed_before, record_pass
from lean_environment import artifact_cache, lean_build_lock
from machine_lock import held_elsewhere, machine_lock

ROOT = Path(__file__).resolve().parent.parent
RECENT = 9  # gates the trend's median is over
# Wall-clock start of this process: a test report older than this is from another run.
PROCESS_STARTED = time.time()
ROSE = 0.25  # a total this much above the recent median is flagged
TAIL = 300  # lines of a failing step's output to print
# Files a command writes: after a conflict in one, rerun the command. A merge
# whose only conflicts are in these files resolves itself: take this branch's
# side, rerun the commands, and continue (their inputs merged cleanly, and
# `just generate --check` in the gate verifies the result).
GENERATE = ["just", "generate"]
LEAN_THEOREMS = ["just", "lean-theorems"]
REGENERATED = [
    ("crates/api/src/generated/", "`just generate`", GENERATE),
    ("crates/python/python/verin/_operations/", "`just generate`", GENERATE),
    ("crates/c/src/generated/", "`just generate`", GENERATE),
    ("crates/python/src/generated/", "`just generate`", GENERATE),
    ("crates/session/src/generated/", "`just generate`", GENERATE),
    ("crates/c/include/", "`just generate`", GENERATE),
    ("crates/format/src/theorems/known.rs", "`just lean-theorems`", LEAN_THEOREMS),
    ("lean/Verin/Audit.lean", "`just lean-theorems` (imports only)", LEAN_THEOREMS),
]
# Paths whose change needs the Lean build and audit: the Lean project and
# the extraction models (inside it today; named in case they move).
LEAN_PATHS = sorted({"lean", *(output for _, _, output in EXTRACTIONS.values())})
# The `lake build` targets: the library, and the audit by name so it runs
# even if the library stopped importing it.
LEAN_TARGETS = ["Verin", "Verin.Audit"]
# Build outputs a `--lean-build` checkout may hold; anything else uncommitted
# there would be built along with the gated commit.
LEAN_OUTPUTS = {".lake", "lake-packages"}
# What `git hash-object -t tree /dev/null` prints: the base when there is no main.
EMPTY_TREE = "4b825dc642cb6eb9a060e54bf8d69288fbee4904"


def git(*arguments: str) -> str:
    return subprocess.run(
        ["git", *arguments], cwd=ROOT, check=True, capture_output=True, text=True
    ).stdout.strip()


def machine_key() -> str:
    """As the test runner names machines: host-os-arch."""
    host = platform.node().split(".")[0] or "machine"
    system = {"darwin": "macos", "win32": "windows"}.get(sys.platform, sys.platform)
    arch = {"arm64": "aarch64", "amd64": "x86_64"}.get(
        platform.machine().lower(), platform.machine().lower()
    )
    return re.sub(r"[^A-Za-z0-9_-]", "-", f"{host}-{system}-{arch}")


def common_directory() -> Path:
    return Path(git("rev-parse", "--path-format=absolute", "--git-common-dir"))


def snapshot_baselines(directory: Path) -> dict[str, bytes]:
    """The JSON files of `directory`, by name."""
    if not directory.is_dir():
        return {}
    return {p.name: p.read_bytes() for p in directory.glob("*.json")}


def restore_baselines(directory: Path, kept: dict[str, bytes]) -> None:
    """Put `directory`'s JSON files back to `kept`, removing files added since."""
    if directory.is_dir():
        for p in directory.glob("*.json"):
            if p.name not in kept:
                p.unlink()
    for name, data in kept.items():
        directory.mkdir(parents=True, exist_ok=True)
        (directory / name).write_bytes(data)


def history_path() -> Path:
    return common_directory() / "cedar-gate-history" / f"{machine_key()}.jsonl"


def target_directory() -> Path:
    return Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "target"))


def environment(jobs: int) -> dict[str, str]:
    """The extraction tools live in `tools/bin` beside the clone (as in
    lean/lakefile.lean), Lean in elan's directory; both are added if present."""
    extra = [ROOT.parent.parent / "tools" / "bin", Path.home() / ".elan" / "bin"]
    path = [str(p) for p in extra if p.is_dir()] + [os.environ.get("PATH", "")]
    env = {**os.environ, "PATH": os.pathsep.join(path), "CARGO_BUILD_JOBS": str(jobs)}
    # Rust performance baselines use an unstamped storage library. The Python
    # step stamps its own cdylib, keeping the shared storage artifact unchanged.
    env.pop("VERIN_SOURCE_STAMP", None)
    return artifact_cache(env)


def steps(
    jobs: int, lean_build: Path | None, report: Path, onto: str | None = None,
    restart: bool = False, accept_regression: str | None = None,
) -> list[tuple[str, list[str], Path]]:
    """Cheap checks first, so a stale file fails in seconds, not after the build.
    `onto` is the branch a landing moves: the test runner updates baselines as
    on that branch, though HEAD is detached while the gate runs."""
    uv = ["uv", "run", "--quiet"]
    baselines = ["--baselines", "restart" if restart else "rolling"] if onto == "main" else []
    # Nothing may get slower on main: a flagged regression fails a landing
    # unless the gate names why it is accepted (--accept-regression).
    if onto == "main" and not accept_regression:
        baselines.append("--fail-on-regression")
    listed = [
        ("fmt", ["cargo", "fmt", "--all", "--check"], ROOT),
        ("lean-theorems", [*uv, "just/lean_theorems.py", "--check"], ROOT),
        ("generate", ["cargo", "run", "-q", "-p", "verin-generate", "--", "--check"], ROOT),
        ("extract-cache-tests", [*uv, "python", "-m", "unittest", "discover", "-s", "just/tests"], ROOT),
        ("extract-arithmetic", [*uv, "just/extract_arithmetic.py", "--check"], ROOT),
        ("extract-polynomials", [*uv, "just/extract_polynomials.py", "--check"], ROOT),
        ("extract-elementary", [*uv, "just/extract_elementary.py", "--check"], ROOT),
        ("extract-lean-translation", [*uv, "just/extract_lean_translation.py", "--check"], ROOT),
        ("extract-checking", [*uv, "just/extract_checking.py", "--check"], ROOT),
        (
            "clippy",
            ["cargo", "clippy", "-q", "--workspace", "--all-targets", "--", "-D", "warnings"],
            ROOT,
        ),
        (
            "test",
            [
                "cargo", "run", "-q", "-p", "verin-test-runner", "--",
                "--workers", str(jobs), "--report", str(report), *baselines,
            ],
            ROOT,
        ),
        ("test-integer-backends", [*uv, "just/test_integer_backends.py"], ROOT),
        # Run both C programs against the installed ABI outside the fast tier.
        ("test-c", ["cargo", "test", "-q", "-p", "verin-c", "--test", "c",
                    "--", "program::", "header::", "--ignored", "--test-threads", "1"], ROOT),
        # Documentation examples (the test runner builds test targets only).
        ("doc-tests", ["cargo", "test", "-q", "--doc", "--workspace"], ROOT),
        ("test-python", [*uv, "just/python.py", "test-gate"], ROOT),
        ("oracle-build", ["cargo", "build", "-q", "--bin", "verin-oracle"], ROOT),
        ("angreal", [sys.executable, "just/angreal.py", str(target_directory() / "debug")], ROOT),
    ]
    if lean_build is not None:
        listed.append(("lean-build", ["lake", "build", *LEAN_TARGETS], lean_build))
        listed.append(("lean-translation-test", [
            "cargo", "test", "-q", "-p", "verin-lean", "--test", "lean",
            "translation::printed_ast_round_trips_through_lean", "--",
            "--ignored", "--exact", "--test-threads", str(jobs),
        ], ROOT))
    return listed


def seconds(value: float) -> str:
    if value >= 60:
        minutes, rest = divmod(round(value), 60)
        return f"{minutes} m {rest:02d} s"
    return f"{value:.1f} s"


def load_history() -> list[dict]:
    path = history_path()
    if not path.exists():
        return []
    gates = []
    for line in path.read_text(encoding="utf-8").splitlines():
        try:
            gates.append(json.loads(line))
        except json.JSONDecodeError:
            continue  # a torn line from an interrupted write
    return gates


def append_history(gate: dict) -> None:
    path = history_path()
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a", encoding="utf-8", newline="\n") as file:
        file.write(json.dumps(gate, separators=(",", ":")) + "\n")


def comparable(history: list[dict], gate: dict) -> list[dict]:
    """The recent passing gates with the same steps, skipped alike, as `gate`."""
    def key(g: dict) -> list:
        return [(step["name"], step.get("skipped", False)) for step in g["steps"]]
    same = [g for g in history if g.get("passed") and key(g) == key(gate)]
    return same[-RECENT:]


def trend(history: list[dict], gate: dict) -> str:
    recent = comparable(history, gate)
    if not recent:
        return "first recorded gate of these steps"
    typical = statistics.median(g["seconds"] for g in recent)
    change = gate["seconds"] / typical - 1 if typical else 0.0
    text = f"recent median {seconds(typical)} ({change:+.0%}, {len(recent)} gates)"
    if len(recent) >= 3 and change > ROSE:
        rises = []
        for step in gate["steps"]:
            past = [s["seconds"] for g in recent for s in g["steps"] if s["name"] == step["name"]]
            if past:
                rises.append((step["seconds"] - statistics.median(past), step["name"]))
        rise, name = max(rises)
        text += f"  ROSE from a recent median of {seconds(typical)}; most: {name} +{seconds(rise)}"
    return text



def failing_regressions(report: Path, since: float) -> bool:
    """Whether a regression finding failed the test run (landings on main)."""
    try:
        if report.stat().st_mtime < since:
            return False
        tests = json.loads(report.read_text())["tests"]
    except (OSError, ValueError, KeyError):
        return False
    regression = {"instruction_regression", "lone_slowdown", "memory_regression"}
    return any(
        test.get("fails") and any(f.get("kind") in regression for f in test.get("findings", []))
        for test in tests
    )


def flagged_regressions(report: Path, since: float) -> list[str]:
    """Instruction regressions the test runner flagged without failing the run.

    A passing gate prints no test report, so these would otherwise go unseen."""
    try:
        if report.stat().st_mtime < since:
            return []
        tests = json.loads(report.read_text())["tests"]
    except (OSError, ValueError, KeyError):
        return []
    return [
        f"{test['id']}: {finding['description']}"
        for test in tests
        for finding in test.get("findings", [])
        if finding.get("kind") == "instruction_regression" and not test.get("fails")
    ]

def summary(gate: dict, history: list[dict]) -> str:
    where = gate["commit"] + ("+changes" if gate["dirty"] else "")
    where += f" ({gate['branch']})" if gate["branch"] else ""
    if gate.get("merged"):
        where += f" merging {gate['merged']}"
    if gate.get("landed") is False and gate["passed"]:
        return f"gate passed on {where} but did not land: the branch moved meanwhile"
    if not gate["passed"]:
        return f"gate FAILED at {gate['failed']} on {where} after {seconds(gate['seconds'])}"
    slowest = max(gate["steps"], key=lambda step: step["seconds"])
    detail = f"slowest {slowest['name']} {seconds(slowest['seconds'])}"
    test = gate.get("test")
    if test:
        detail += f" (test build {seconds(test['build'])}, edit-to-test {seconds(test['edit_to_test'])})"
    return (
        f"gate passed on {where} in {seconds(gate['seconds'])}: "
        f"{trend(history, gate)}; {detail}"
    )


def step_table(gate: dict, history: list[dict]) -> str:
    recent = comparable(history, gate) if gate["passed"] else []
    lines = [f"{'step':<22}{'time':>10}{'median':>10}"]
    for step in gate["steps"]:
        past = [s["seconds"] for g in recent for s in g["steps"] if s["name"] == step["name"]]
        median = seconds(statistics.median(past)) if past else "-"
        mark = "" if step["ok"] else "  FAILED"
        mark += "  skipped (unchanged)" if step.get("skipped") else ""
        lines.append(f"{step['name']:<22}{seconds(step['seconds']):>10}{median:>10}{mark}")
        if step["name"] == "test" and gate.get("test"):
            test = gate["test"]
            lines.append(f"{'  build':<22}{seconds(test['build']):>10}")
            lines.append(f"{'  run':<22}{seconds(test['edit_to_test'] - test['build']):>10}")
    lines.append(f"{'total':<22}{seconds(gate['seconds']):>10}")
    return "\n".join(lines)


def gate_table(gates: list[dict]) -> str:
    lines = [
        f"{'date (UTC)':<18}{'commit':<12}{'branch':<22}{'result':<22}"
        f"{'total':>10}{'test build':>12}{'test run':>10}"
    ]
    for gate in gates:
        result = "passed" if gate["passed"] else f"failed: {gate['failed']}"
        result += ", not landed" if gate["passed"] and gate.get("landed") is False else ""
        test = gate.get("test")
        build = seconds(test["build"]) if test else "-"
        run = seconds(test["edit_to_test"] - test["build"]) if test else "-"
        branch = gate.get("merged") and f"<- {gate['merged']}" or gate.get("branch") or "-"
        lines.append(
            f"{gate['date'][:16].replace('T', ' '):<18}{gate['commit']:<12}{branch[:21]:<22}"
            f"{result[:21]:<22}{seconds(gate['seconds']):>10}{build:>12}{run:>10}"
        )
    return "\n".join(lines)


def landing_path() -> Path:
    """The pending landing of this worktree: written when `--merge` detaches
    HEAD, removed when the branch advances or is restored."""
    return Path(git("rev-parse", "--path-format=absolute", "--git-dir")) / "cedar-gate-landing.json"


def pending_landing(*, after_merge: bool = False) -> dict | None:
    """A landing still detached on top of where it started. Without a fresh
    merge worker, a note with unchanged HEAD means the user undid the merge."""
    path = landing_path()
    if not path.exists():
        return None
    landing = json.loads(path.read_text(encoding="utf-8"))
    if merging():
        return landing  # still resolving
    detached = not git("branch", "--show-current")
    above = subprocess.run(
        ["git", "merge-base", "--is-ancestor", landing["before"], "HEAD"], cwd=ROOT
    ).returncode == 0
    if detached and above and (after_merge or git("rev-parse", "HEAD") != landing["before"]):
        return landing
    path.unlink()
    return None


def regenerable(names: list[str]) -> list[list[str]] | None:
    """The commands that rewrite every conflicted file, in order, or None if
    any conflict is in a file no command writes."""
    commands: list[list[str]] = []
    for name in names:
        command = next((c for prefix, _, c in REGENERATED if name.startswith(prefix)), None)
        if command is None:
            return None
        if command not in commands:
            commands.append(command)
    return commands


def regenerate(conflicted: list[str], message: str) -> bool:
    """Resolve a merge whose only conflicts are generated files: take this
    branch's side, rerun their commands, and commit the merge. On any failure
    the merge is left in place, as for any other conflict."""
    commands = regenerable(conflicted)
    if not commands:
        return False
    print("merge conflicts only in generated files: regenerating " + ", ".join(conflicted))
    git("checkout", "--ours", "--", *conflicted)
    for command in commands:
        run = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
        if run.returncode != 0:
            print(run.stdout + run.stderr, end="", file=sys.stderr)
            print(f"{' '.join(command)} failed while resolving the merge", file=sys.stderr)
            return False
    written = sorted({p for p, _, c in REGENERATED if c in commands and (ROOT / p).exists()})
    if written:
        git("add", "--update", "--", *written)
    git("add", "--", *conflicted)
    if git("diff", "--name-only", "--diff-filter=U"):
        return False
    git("commit", "-q", "--no-edit", "-m", message)
    return True


def merging() -> bool:
    return (Path(git("rev-parse", "--git-dir")) / "MERGE_HEAD").exists()


def merge(branch: str) -> dict | None:
    """Merges `branch` on a detached HEAD at the checked-out branch, so the
    branch itself does not move until the gate passes; returns the landing
    (branch, commit before, merged branch). Never continues past a conflict
    and never aborts or deletes anything: a conflicted merge is left in place
    to resolve (then commit and run the gate) or to undo."""
    if merging():
        print("a merge is already in progress: finish or abort it first", file=sys.stderr)
        return None
    if git("status", "--porcelain", "--untracked-files=no"):
        print("uncommitted changes: commit or stash them before merging", file=sys.stderr)
        return None
    target = git("branch", "--show-current")
    if not target:
        print("HEAD is detached: check out the branch to land on (main) first", file=sys.stderr)
        return None
    landing = {"branch": target, "before": git("rev-parse", "HEAD"), "merged": branch}
    git("checkout", "-q", "--detach")  # same commit: no file changes
    landing_path().write_text(json.dumps(landing) + "\n", encoding="utf-8")
    # The message git would write on the branch (on a detached HEAD it says "into HEAD").
    message = f"Merge branch '{branch}'" + ("" if target in ("main", "master") else f" into {target}")
    result = subprocess.run(
        ["git", "merge", "--no-edit", "-m", message, branch], cwd=ROOT, capture_output=True, text=True
    )
    conflicted = git("diff", "--name-only", "--diff-filter=U").splitlines()
    if conflicted and regenerate(conflicted, message):
        conflicted = []
        result = subprocess.CompletedProcess(result.args, 0, result.stdout, result.stderr)
    if result.returncode != 0 or conflicted:
        print(result.stdout + result.stderr, end="", file=sys.stderr)
        if not conflicted and git("rev-parse", "HEAD") == landing["before"]:
            restore(landing)  # failed before merging anything (an unknown branch)
            return None
        if conflicted:
            print("\nmerge CONFLICTED in:", file=sys.stderr)
            for name in conflicted:
                remedy = next((r for prefix, r, _ in REGENERATED if name.startswith(prefix)), "")
                print(f"  {name}{remedy and f'  (generated: take either side, then {remedy})'}", file=sys.stderr)
        print(
            f"{target} has not moved; the merge is on a detached HEAD. Resolve, "
            "`git commit --no-edit`, then `just gate` (it lands on a pass); or undo with "
            f"`git merge --abort && git switch {target}`. Nothing was deleted.",
            file=sys.stderr,
        )
        return None
    print(f"merged {branch}: now {git('rev-parse', '--short=10', 'HEAD')} ({target} not moved yet)")
    if len(git("rev-list", "--parents", "-n1", "HEAD").split()) == 3:  # not a fast-forward
        base = git("merge-base", "HEAD^1", "HEAD^2")
        ours = set(git("diff", "--name-only", base, "HEAD^1").splitlines())
        theirs = set(git("diff", "--name-only", base, "HEAD^2").splitlines())
        for name in sorted(ours & theirs):
            if git("check-attr", "merge", "--", name).endswith(": union"):
                print(f"note: {name} was union-merged (both sides changed it): look for duplicated lines")
    return landing


def land(landing: dict) -> bool:
    """Moves the branch to the gated commit if it is still where the landing
    began, and reattaches HEAD to it; neither touches the working tree."""
    ref = f"refs/heads/{landing['branch']}"
    moved = subprocess.run(
        ["git", "update-ref", "-m", f"gate: land {landing['merged']}", ref, "HEAD", landing["before"]],
        cwd=ROOT, capture_output=True, text=True,
    )
    if moved.returncode != 0:
        print(
            f"{landing['branch']} moved during the gate, so it was not advanced: "
            f"the gated commit is {git('rev-parse', '--short=10', 'HEAD')} (HEAD, detached)",
            file=sys.stderr,
        )
        return False
    git("symbolic-ref", "-m", "gate: land", "HEAD", ref)
    landing_path().unlink(missing_ok=True)
    return True


def restore(landing: dict) -> None:
    """Returns the checkout to the untouched branch. The tree was clean when
    the landing began, so anything a step changed is discarded."""
    changed = git("status", "--porcelain", "--untracked-files=no")
    if changed:
        print(f"discarding changes made during the gate:\n{changed}", file=sys.stderr)
    git("checkout", "-q", "--force", landing["branch"])
    landing_path().unlink(missing_ok=True)


def run_gate(arguments: argparse.Namespace) -> int:
    history = load_history()
    started = time.perf_counter()
    recorded: list[dict] = []
    landing = pending_landing(after_merge=arguments.after_merge is not None)
    if arguments.after_merge is not None:
        if not landing or landing["merged"] != arguments.merge or merging():
            print("cannot resume without a committed pending merge", file=sys.stderr)
            return 1
        started = arguments.after_merge
        recorded.append({"name": "merge", "seconds": round(time.perf_counter() - started, 2), "ok": True})
    elif arguments.merge:
        if landing:
            print(
                f"a landing of {landing['merged']} is pending on this detached HEAD: "
                "`just gate` to finish it",
                file=sys.stderr,
            )
            return 1
        landing = merge(arguments.merge)
        if landing is None:
            return 1
        # A merge can replace this driver or a module already imported in
        # this process. Check the merged commit with its own gate and cache
        # schema, not with the version that happened to start the merge.
        # The driver uses only the standard library. Reuse this interpreter
        # and PATH; a nested `uv run` prepends its bin directory a second
        # time and would invalidate source fingerprints across gate modes.
        try:
            return subprocess.run([
                sys.executable, str(ROOT / "just/gate.py"), *sys.argv[1:],
                "--after-merge", repr(started),
            ], cwd=ROOT).returncode
        finally:
            if landing_path().exists():
                restore(landing)
    elif landing and merging():
        print("the merge is not committed yet: resolve, then `git commit --no-edit`", file=sys.stderr)
        return 1
    elif landing:
        print(f"landing {landing['merged']} onto {landing['branch']} (resolved merge)")
    try:
        return gate_steps(arguments, history, started, recorded, landing)
    finally:
        if landing and landing_path().exists():
            restore(landing)  # failed or interrupted: the branch never moved


def lean_base(landing: dict | None) -> str:
    """What the Lean requirement compares with: the commit a landing moves,
    else the merge base with main (the empty tree when there is no main, so
    everything counts as changed)."""
    if landing:
        return landing["before"]
    base = subprocess.run(
        ["git", "merge-base", "HEAD", "main"], cwd=ROOT, capture_output=True, text=True
    )
    return base.stdout.strip() if base.returncode == 0 and base.stdout.strip() else EMPTY_TREE


def lean_changes(landing: dict | None) -> list[str]:
    """The Lean files (models included) the gated commit changes since the
    base, then any uncommitted ones, each marked."""
    committed = git("diff", "--name-only", lean_base(landing), "HEAD", "--", *LEAN_PATHS)
    uncommitted = git("status", "--porcelain", "--", *LEAN_PATHS)
    return committed.splitlines() + [f"uncommitted: {line}" for line in uncommitted.splitlines()]


def lean_directory_problem(directory: Path) -> str | None:
    """Why `directory` cannot hold the Lean build of the gated commit, or
    None. `git checkout --detach` would carry uncommitted edits and untracked
    files into the build, so the checkout must be clean apart from Lake's
    build outputs, and `directory` must be its `lean/` folder."""
    def run(*arguments: str) -> subprocess.CompletedProcess:
        return subprocess.run(
            ["git", "-C", str(directory), *arguments], capture_output=True, text=True
        )
    if not directory.is_dir():
        return f"--lean-build {directory}: no such directory"
    prefix = run("rev-parse", "--show-prefix")
    if prefix.returncode != 0:
        return f"--lean-build {directory} is not in a git checkout:\n{prefix.stderr.strip()}"
    if prefix.stdout.strip() != "lean/":
        return f"--lean-build {directory} is not the `lean/` folder of a checkout"
    status = run("status", "--porcelain")
    if status.returncode != 0:
        return f"git status failed in {directory}:\n{status.stderr.strip()}"
    dirty = [
        line for line in status.stdout.splitlines()
        if not LEAN_OUTPUTS & set(line[3:].strip('"').split("/"))
    ]
    if dirty:
        listing = "\n".join(f"  {line}" for line in dirty[:20])
        more = f"\n  ... and {len(dirty) - 20} more" if len(dirty) > 20 else ""
        return (
            f"--lean-build {directory}: its checkout has uncommitted changes, which the build "
            f"would include; commit, stash or remove them:\n{listing}{more}"
        )
    return None


def lean_preflight(arguments: argparse.Namespace, landing: dict | None) -> tuple[str | None, bool]:
    """A reason the gate cannot pass before any step runs, and whether this
    gate must include the Lean build and audit."""
    changed = lean_changes(landing)
    required = bool(changed)
    listing = "\n".join(f"  {name}" for name in changed[:20])
    if any(name.startswith("uncommitted: ") for name in changed):
        return (
            "uncommitted changes under lean/: the Lean build checks the committed HEAD only; "
            f"commit them first:\n{listing}"
        ), required
    if required and arguments.lean_build is None:
        return (
            "lean/ (or an extraction model) changed since the base, so the Lean build and audit "
            "must run: pass --lean-build DIR (the `lean/` folder of a clean checkout with Mathlib "
            f"built):\n{listing}"
        ), required
    if arguments.lean_build is not None:
        return lean_directory_problem(arguments.lean_build), required
    return None, required


def gate_steps(
    arguments: argparse.Namespace, history: list[dict], started: float,
    recorded: list[dict], landing: dict | None,
) -> int:
    failed = None
    output = ""
    problem, lean_required = lean_preflight(arguments, landing)
    if problem:
        failed, output = "lean-preflight", problem
        print("  lean-preflight ... FAILED", flush=True)
        recorded.append({"name": failed, "seconds": 0.0, "ok": False})
    report = target_directory() / "test-runner" / "report.json"
    environ = environment(arguments.jobs)
    common = common_directory()
    onto = landing["branch"] if landing else None
    # A landing on main updates the test baselines as its tests pass. Keep a copy so a
    # gate that does not land leaves them as they were: otherwise a failed gate's
    # samples become the next gate's reference and flag regressions nobody made.
    baselines = common_directory() / "cedar-test-baselines"
    kept = snapshot_baselines(baselines) if onto == "main" else None
    lean_lock = contextlib.ExitStack()
    for name, command, directory in [] if failed else steps(
        arguments.jobs, arguments.lean_build, report, onto, arguments.restart_baselines,
        getattr(arguments, "accept_regression", None),
    ):
        fingerprint = None
        begun = time.perf_counter()
        if name in EXTRACTIONS and not arguments.no_skip:
            fingerprint = Fingerprints(environ).of(name)
            if passed_before(common, name, fingerprint):
                elapsed = time.perf_counter() - begun
                print(f"  {name} ... skipped: inputs unchanged since a passing check ({seconds(elapsed)})")
                recorded.append({"name": name, "seconds": round(elapsed, 2), "ok": True, "skipped": True})
                continue
            # The LLBC stage can prove a hit even if source fingerprinting
            # was unavailable (for example, offline Cargo metadata failed).
            command = [*command, "--gate-cache", str(common)]
        if name in EXTRACTIONS and held_elsewhere("extract"):
            print(f"  {name}: Aeneas lock is held; Charon and the LLBC cache check can proceed", flush=True)
        if name == "lean-build":
            # Gates sharing DIR must not interleave. Hold its lock from checking out
            # the gated commit until this gate's Lean steps end, so another
            # gate cannot switch DIR to its own commit in between.
            # One lock per build directory: gates using different directories
            # (one per lane) build in parallel; gates sharing one take turns.
            lock = lean_build_lock(arguments.lean_build)
            if held_elsewhere(lock):
                print("  lean-build: another gate holds this Lean checkout; waiting for it")
            lean_lock.enter_context(machine_lock(lock))
            commit = git("rev-parse", "HEAD")
            subprocess.run(["git", "checkout", "-q", "--detach", commit], cwd=arguments.lean_build, check=True)
        print(f"  {name} ...", end="", flush=True)
        step_environment = environ
        if name == "lean-translation-test":
            step_environment = {**environ, "VERIN_LEAN_PROJECT": str(arguments.lean_build.resolve())}
        result = subprocess.run(
            command, cwd=directory, env=step_environment, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, text=True, errors="replace",
        )
        if result.returncode == 0 and fingerprint is not None:
            if fingerprint == Fingerprints(environ).of(name):
                # Unchanged while it ran: the inputs it checked are these.
                record_pass(common, name, fingerprint)
        elapsed = time.perf_counter() - begun
        detail = ""
        record = {"name": name, "seconds": round(elapsed, 2), "ok": result.returncode == 0}
        if name in EXTRACTIONS and result.returncode == 0:
            timings = result.stdout.rstrip().splitlines()[-1:]
            if timings and timings[0].startswith("Charon "):
                record["detail"] = timings[0]
                detail = f" ({timings[0]})"
        print(f" {seconds(elapsed)}{detail}" + ("" if result.returncode == 0 else "  FAILED"), flush=True)
        recorded.append(record)
        if result.returncode != 0:
            failed, output = name, result.stdout
            break
    lean_lock.close()
    built = any(s["name"] == "lean-build" and s["ok"] and not s.get("skipped") for s in recorded)
    if lean_required and failed is None and not built:
        # A positive requirement: the build must have run, not merely been asked for.
        failed, output = "lean-build", "lean/ changed, but no Lean build and audit ran in this gate"
    gated = git("rev-parse", "HEAD")
    landed = failed is None and landing is not None and land(landing)
    if kept is not None and not landed:
        restore_baselines(baselines, kept)
    gate = {
        "date": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "commit": gated[:10],
        "branch": landing["branch"] if landing else git("branch", "--show-current"),
        "merged": landing["merged"] if landing else None,
        "dirty": bool(git("status", "--porcelain", "--untracked-files=no")),
        "jobs": arguments.jobs,
        "passed": failed is None,
        "failed": failed,
        "seconds": round(time.perf_counter() - started, 2),
        "steps": recorded,
    }
    if getattr(arguments, "accept_regression", None):
        gate["accepted_regression"] = arguments.accept_regression
    if any(step["name"] == "test" and step["ok"] for step in recorded) and report.exists():
        data = json.loads(report.read_text(encoding="utf-8"))
        gate["test"] = {
            "build": data["build_milliseconds"] / 1000,
            "edit_to_test": data["edit_to_test_milliseconds"] / 1000,
            "tests": data["counts"]["passed"],
        }
    if landing:
        gate["landed"] = landed
    append_history(gate)
    if failed:
        lines = output.rstrip().splitlines()
        if len(lines) > TAIL:
            print(f"... ({len(lines) - TAIL} earlier lines not shown)")
        print("\n".join(lines[-TAIL:]))
    if landing and failed:
        print(
            f"\n{landing['branch']} was not moved (still {landing['before'][:10]}). The gated merge is "
            f"{gated[:10]}; to reproduce: `git switch --detach {gated[:10]}` and `just gate`, "
            f"or merge {landing['branch']} into {landing['merged']} on its own worktree.",
        )
    if arguments.detail:
        print()
        print(step_table(gate, history))
        print()
        print(gate_table((history + [gate])[-arguments.last:]))
    if failed == "test" and failing_regressions(report, PROCESS_STARTED):
        print("a flagged regression failed this landing: fix it, or re-run with "
              "--accept-regression REASON if it is a justified trade-off")
    flagged = flagged_regressions(report, PROCESS_STARTED)
    if flagged and not failed:
        print("instruction regressions (flagged, not failing):")
        for line in flagged:
            print(f"  {line}")
    print(summary(gate, history))
    if landed:
        print(f"{landing['branch']} is now {gated[:10]}")
    return 0 if landed or (failed is None and landing is None) else 1


def main() -> int:
    parser = argparse.ArgumentParser(
        prog="just gate", description="Run the merge gate and record its time."
    )
    parser.add_argument("--merge", metavar="BRANCH", help="merge BRANCH first; stop on conflict")
    parser.add_argument("--after-merge", type=float, help=argparse.SUPPRESS)
    parser.add_argument("--detail", action="store_true", help="per-step table and recent gates")
    parser.add_argument(
        "--show", metavar="N", nargs="?", type=int, const=10,
        help="print the last N gates (default 10) and the latest's steps; run nothing",
    )
    parser.add_argument(
        "--lean-build", metavar="DIR", type=Path,
        help="also build the gated commit's Lean project and audit in DIR (a clean checkout's lean/); "
        "required when lean/ changed",
    )
    parser.add_argument("--jobs", type=int, default=2, help="build jobs and test workers")
    parser.add_argument(
        "--no-skip", action="store_true", help="run extraction checks even when their inputs are unchanged"
    )
    parser.add_argument(
        "--accept-regression", metavar="REASON",
        help="land on main despite flagged regressions, recording REASON (a justified trade-off)",
    )
    parser.add_argument(
        "--restart-baselines", action="store_true",
        help="when landing on main, the test run replaces the baselines' samples",
    )
    arguments = parser.parse_args()
    arguments.last = 10
    if arguments.show is not None:
        history = load_history()
        if not history:
            print(f"no gates recorded yet ({history_path()})")
            return 0
        print(gate_table(history[-arguments.show:]))
        print()
        print(step_table(history[-1], history[:-1]))
        return 0
    return run_gate(arguments)


if __name__ == "__main__":
    sys.exit(main())
