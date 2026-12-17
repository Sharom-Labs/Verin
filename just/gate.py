# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""The merge gate: every check a branch must pass before it lands on main,
in order, stopping at the first failure. Each gate's step times are
appended to this machine's gate history, and the summary compares the
total with the recent median.

    gate.py                      run the gate on the current checkout
    gate.py --merge BRANCH       merge BRANCH first (stops on any conflict)
    gate.py --detail             also print the per-step table and recent gates
    gate.py --show [N]           print the last N gates (default 10); run nothing
    gate.py --lean-build DIR     also run `lake build` in DIR (off by default)
    gate.py --jobs N             build jobs and test workers (default 3)
    gate.py --no-skip            run every extraction check, even unchanged ones

The three extraction checks run in parallel, and one whose inputs are byte
for byte those of an earlier passing check is skipped (see extract_cache.py).

History: `<git-common-dir>/cedar-gate-history/<machine>.jsonl`, one JSON
object per gate, beside the test runner's baselines: never committed
(timings are machine-specific), shared by every worktree, and kept across
`cargo clean`. See docs/landing.md.
"""

import argparse
import json
import os
import platform
import re
import statistics
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from pathlib import Path

from extract_cache import EXTRACTIONS, Fingerprints, passed_before, record_pass

ROOT = Path(__file__).resolve().parent.parent
RECENT = 9  # gates the trend's median is over
ROSE = 0.25  # a total this much above the recent median is flagged
TAIL = 300  # lines of a failing step's output to print
# Files a command writes: after a conflict in one, rerun the command.
REGENERATED = [
    ("crates/api/src/generated/", "`just generate`"),
    ("crates/python/python/cedar/_operations/", "`just generate`"),
    ("crates/c/src/generated/", "`just generate`"),
    ("crates/c/include/", "`just generate`"),
    ("crates/checking/src/theorems/known.rs", "`just lean-theorems`"),
    ("lean/Cedar/Audit.lean", "`just lean-theorems` (imports only)"),
]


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


def history_path() -> Path:
    return common_directory() / "cedar-gate-history" / f"{machine_key()}.jsonl"


def target_directory() -> Path:
    return Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "target"))


def environment(jobs: int) -> dict[str, str]:
    """The extraction tools live in `tools/bin` beside the clone (as in
    lean/lakefile.lean), Lean in elan's directory; both are added if present."""
    extra = [ROOT.parent.parent / "tools" / "bin", Path.home() / ".elan" / "bin"]
    path = [str(p) for p in extra if p.is_dir()] + [os.environ.get("PATH", "")]
    return {**os.environ, "PATH": os.pathsep.join(path), "CARGO_BUILD_JOBS": str(jobs)}


def steps(jobs: int, lean_build: Path | None, report: Path) -> list[tuple[str, list[str], Path]]:
    """Cheap checks first, so a stale file fails in seconds, not after the build."""
    uv = ["uv", "run", "--quiet"]
    listed = [
        ("fmt", ["cargo", "fmt", "--all", "--check"], ROOT),
        ("lean-theorems", [*uv, "just/lean_theorems.py", "--check"], ROOT),
        ("generate", ["cargo", "run", "-q", "-p", "cedar-generate", "--", "--check"], ROOT),
        ("extract-arithmetic", [*uv, "just/extract_arithmetic.py", "--check"], ROOT),
        ("extract-polynomials", [*uv, "just/extract_polynomials.py", "--check"], ROOT),
        ("extract-elementary", [*uv, "just/extract_elementary.py", "--check"], ROOT),
        (
            "clippy",
            ["cargo", "clippy", "-q", "--workspace", "--all-targets", "--", "-D", "warnings"],
            ROOT,
        ),
        (
            "test",
            [
                "cargo", "run", "-q", "-p", "cedar-test-runner", "--",
                "--workers", str(jobs), "--report", str(report),
            ],
            ROOT,
        ),
        ("test-python", [*uv, "just/python.py", "test"], ROOT),
    ]
    if lean_build is not None:
        listed.append(("lean-build", ["lake", "build"], lean_build))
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


def summary(gate: dict, history: list[dict]) -> str:
    where = gate["commit"] + ("+changes" if gate["dirty"] else "")
    where += f" ({gate['branch']})" if gate["branch"] else ""
    if gate.get("merged"):
        where += f" merging {gate['merged']}"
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
        test = gate.get("test")
        build = seconds(test["build"]) if test else "-"
        run = seconds(test["edit_to_test"] - test["build"]) if test else "-"
        branch = gate.get("merged") and f"<- {gate['merged']}" or gate.get("branch") or "-"
        lines.append(
            f"{gate['date'][:16].replace('T', ' '):<18}{gate['commit']:<12}{branch[:21]:<22}"
            f"{result[:21]:<22}{seconds(gate['seconds']):>10}{build:>12}{run:>10}"
        )
    return "\n".join(lines)


def merge(branch: str) -> bool:
    """Merges `branch` into the checkout. Never continues past a conflict and
    never aborts or deletes anything: a conflicted merge is left in place to
    resolve (then commit and run the gate) or to undo with `git merge --abort`."""
    if (Path(git("rev-parse", "--git-dir")) / "MERGE_HEAD").exists():
        print("a merge is already in progress: finish or abort it first", file=sys.stderr)
        return False
    if git("status", "--porcelain", "--untracked-files=no"):
        print("uncommitted changes: commit or stash them before merging", file=sys.stderr)
        return False
    result = subprocess.run(
        ["git", "merge", "--no-edit", branch], cwd=ROOT, capture_output=True, text=True
    )
    conflicted = git("diff", "--name-only", "--diff-filter=U").splitlines()
    if result.returncode != 0 or conflicted:
        print(result.stdout + result.stderr, end="", file=sys.stderr)
        if conflicted:
            print("\nmerge CONFLICTED in:", file=sys.stderr)
            for name in conflicted:
                remedy = next((r for prefix, r in REGENERATED if name.startswith(prefix)), "")
                print(f"  {name}{remedy and f'  (generated: take either side, then {remedy})'}", file=sys.stderr)
            print(
                "resolve, `git commit --no-edit`, then `just gate`; "
                "or `git merge --abort`. Nothing was deleted.",
                file=sys.stderr,
            )
        return False
    print(f"merged {branch}: now {git('rev-parse', '--short=10', 'HEAD')}")
    if len(git("rev-list", "--parents", "-n1", "HEAD").split()) == 3:  # not a fast-forward
        base = git("merge-base", "HEAD^1", "HEAD^2")
        ours = set(git("diff", "--name-only", base, "HEAD^1").splitlines())
        theirs = set(git("diff", "--name-only", base, "HEAD^2").splitlines())
        for name in sorted(ours & theirs):
            if git("check-attr", "merge", "--", name).endswith(": union"):
                print(f"note: {name} was union-merged (both sides changed it): look for duplicated lines")
    return True


def run_step(run: tuple, environ: dict[str, str], grouped: bool) -> tuple[float, int, str]:
    name, command, directory, _ = run
    if not grouped:
        print(f"  {name} ...", end="", flush=True)
    begun = time.perf_counter()
    result = subprocess.run(
        command, cwd=directory, env=environ, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, text=True, errors="replace",
    )
    elapsed = time.perf_counter() - begun
    status = "" if result.returncode == 0 else "  FAILED"
    print(f"    {name} {seconds(elapsed)}{status}" if grouped else f" {seconds(elapsed)}{status}", flush=True)
    return elapsed, result.returncode, result.stdout


def run_gate(arguments: argparse.Namespace) -> int:
    history = load_history()
    before = git("rev-parse", "HEAD")
    started = time.perf_counter()
    recorded: list[dict] = []
    if arguments.merge:
        if not merge(arguments.merge):
            return 1
        recorded.append({"name": "merge", "seconds": round(time.perf_counter() - started, 2), "ok": True})
        lean_changed = git("diff", "--name-only", before, "HEAD", "--", "lean")
        if lean_changed and arguments.lean_build is None:
            print("note: lean/ changed; pass --lean-build DIR to include a lake build")
    report = target_directory() / "test-runner" / "report.json"
    environ = environment(arguments.jobs)
    failed = None
    output = ""
    listed = steps(arguments.jobs, arguments.lean_build, report)
    fingerprints = None
    index = 0
    while index < len(listed) and failed is None:
        # Consecutive extraction checks form one group, run in parallel.
        group = [listed[index]]
        while (
            group[0][0] in EXTRACTIONS
            and index + len(group) < len(listed)
            and listed[index + len(group)][0] in EXTRACTIONS
        ):
            group.append(listed[index + len(group)])
        index += len(group)
        runs = []
        for name, command, directory in group:
            fingerprint = None
            if name in EXTRACTIONS and not arguments.no_skip:
                begun = time.perf_counter()
                fingerprints = fingerprints or Fingerprints(environ)
                fingerprint = fingerprints.of(name)
                if passed_before(common_directory(), name, fingerprint):
                    elapsed = time.perf_counter() - begun
                    print(f"  {name} ... skipped: inputs unchanged since a passing check ({seconds(elapsed)})")
                    recorded.append(
                        {"name": name, "seconds": round(elapsed, 2), "ok": True, "skipped": True}
                    )
                    continue
            runs.append((name, command, directory, fingerprint))
        if len(runs) > 1:
            print(f"  {', '.join(run[0] for run in runs)} in parallel ...", flush=True)
        with ThreadPoolExecutor(max_workers=max(1, len(runs))) as pool:
            results = list(pool.map(lambda run: run_step(run, environ, len(runs) > 1), runs))
        for (name, _, _, fingerprint), (elapsed, code, text) in zip(runs, results):
            recorded.append({"name": name, "seconds": round(elapsed, 2), "ok": code == 0})
            if code != 0 and failed is None:
                failed, output = name, text
            elif code == 0 and fingerprint is not None and fingerprint == fingerprints.of(name):
                # Unchanged while it ran: the inputs it checked are these.
                record_pass(common_directory(), name, fingerprint)
    gate = {
        "date": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "commit": git("rev-parse", "--short=10", "HEAD"),
        "branch": git("branch", "--show-current"),
        "merged": arguments.merge,
        "dirty": bool(git("status", "--porcelain", "--untracked-files=no")),
        "jobs": arguments.jobs,
        "passed": failed is None,
        "failed": failed,
        "seconds": round(time.perf_counter() - started, 2),
        "steps": recorded,
    }
    if any(step["name"] == "test" and step["ok"] for step in recorded) and report.exists():
        data = json.loads(report.read_text(encoding="utf-8"))
        gate["test"] = {
            "build": data["build_milliseconds"] / 1000,
            "edit_to_test": data["edit_to_test_milliseconds"] / 1000,
            "tests": data["counts"]["passed"],
        }
    append_history(gate)
    if failed:
        lines = output.rstrip().splitlines()
        if len(lines) > TAIL:
            print(f"... ({len(lines) - TAIL} earlier lines not shown)")
        print("\n".join(lines[-TAIL:]))
    if arguments.detail:
        print()
        print(step_table(gate, history))
        print()
        print(gate_table((history + [gate])[-arguments.last:]))
    print(summary(gate, history))
    return 0 if failed is None else 1


def main() -> int:
    parser = argparse.ArgumentParser(
        prog="just gate", description="Run the merge gate and record its time."
    )
    parser.add_argument("--merge", metavar="BRANCH", help="merge BRANCH first; stop on conflict")
    parser.add_argument("--detail", action="store_true", help="per-step table and recent gates")
    parser.add_argument(
        "--show", metavar="N", nargs="?", type=int, const=10,
        help="print the last N gates (default 10) and the latest's steps; run nothing",
    )
    parser.add_argument("--lean-build", metavar="DIR", type=Path, help="also `lake build` in DIR")
    parser.add_argument("--jobs", type=int, default=3, help="build jobs and test workers")
    parser.add_argument(
        "--no-skip", action="store_true", help="run extraction checks even when their inputs are unchanged"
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
