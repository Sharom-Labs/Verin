# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Cedar against Mathematica (`just bench-mathematica`): size sweeps of
heavy kernels, Gruntz limits, and per-call overhead loops, measured on
both sides in retired instructions (CAS work only) and wall time, with
each answer checked against the other.

    uv run just/bench_mathematica.py sweeps [--only NAME]... [--load 8]
    uv run just/bench_mathematica.py report

Each size runs in paired rounds (a Cedar process, then a fresh kernel), at
background priority. Before every size the machine must be quiet (load
and no gate, see `--load`). A sweep stops after the first size where
either side passes `--stop` seconds. Results merge into
`benchmarks/mathematica/sweeps.json`; never run from regular tests.
See docs/design/mathematica-comparison.md.
"""

import argparse
import datetime
import json
import platform
import statistics
import subprocess
import sys
from pathlib import Path

import mathematica_cedar as cedar
import mathematica_kernel as kernel
from mathematica_checks import check_code
from mathematica_sweeps import SWEEPS

ROOT = Path(__file__).resolve().parent.parent
STORE = ROOT / "benchmarks" / "mathematica" / "sweeps.json"


def median(values):
    values = [v for v in values if v is not None]
    return statistics.median(values) if values else None


def wolfram_script(item: dict, warm: dict | None, cedar_result: dict, reps: int, limit: float, stop: float) -> str:
    lines = []
    if warm is not None:
        # Package loading and first-call costs, on the sweep's smallest size.
        lines.append(f"Block[{{}}, {warm['setup']} TimeConstrained[{warm['body']}, {limit}]];")
    lines.append(item["setup"])
    lines.append(f"{{samples, r}} = cedarMeasure[{item['body']}, {reps}, 0, {limit}, {stop}];")
    lines.append(f"If[r === $Aborted, ok = Missing[\"timeout\"]; detail = \"\", "
                 f"{check_code(item['check'], item, cedar_result)}];")
    lines.append('cedarEmit[<|"samples" -> samples, "ok" -> If[MissingQ[ok], ToString[ok], ok], '
                 '"detail" -> StringTake[ToString[detail], UpTo[400]], "leaf_count" -> LeafCount[r]|>];')
    return "\n".join(lines)


def side_summary(samples: list[dict], key_seconds: str) -> dict:
    counts = [s.get("instructions") for s in samples if s.get("instructions") is not None]
    middle = median(counts)
    return {
        "instructions": middle,
        "seconds": median([s.get(key_seconds) for s in samples]),
        "samples": len(samples),
        # A/A noise: (max - min) / median of repeated identical runs.
        "spread": (max(counts) - min(counts)) / middle if len(counts) > 1 and middle else None,
    }


def run_size(name: str, n, sizes: list, plan: dict, options, session) -> dict:
    build, _, _ = SWEEPS[name]
    item = build(n)
    warm = build(sizes[0]) if n == sizes[0] else None
    cedar_samples, wolfram_samples, row = [], [], {"n": n}
    for _ in range(plan["rounds"]):
        request = dict(item["cedar"], repeats=plan["reps"], warm_up=plan["warm"])
        result = cedar.run(request, timeout=options.limit * (plan["reps"] + 1) + 30)
        if result.get("error"):
            row["cedar_error"] = str(result["error"])[:300]
        else:
            cedar_samples += [
                {"instructions": i, "seconds": w / 1e9}
                for i, w in zip(result["instructions"], result["wall_nanoseconds"])
            ]
            row["cedar_result_length"] = len(result.get("result") or "")
        script = wolfram_script(item, warm, result, plan["reps"], options.limit, options.stop)
        output = (session.run(script, timeout=options.limit * (plan["reps"] + 2) + 600) or [{"error": "no output"}])[-1]
        if "error" in output:
            row["mathematica_error"] = output.get("error") + " " + output.get("stdout", "")[-300:]
            break
        wolfram_samples += output["samples"]
        row["check"] = output["ok"]
        row["check_detail"] = output["detail"]
        row["mathematica_leaf_count"] = output.get("leaf_count")
        if any(s.get("aborted") for s in output["samples"]):
            row["mathematica_timeout"] = options.limit
        if result.get("error"):
            break
    row["cedar"] = side_summary(cedar_samples, "seconds")
    row["mathematica"] = side_summary(wolfram_samples, "seconds")
    row["mathematica"]["cycles"] = median([s.get("cycles") for s in wolfram_samples])
    return row


def plan_after(row: dict | None) -> dict:
    if row is None:
        return {"rounds": 2, "reps": 3, "warm": True}
    worst = max(
        (row.get(side, {}).get("seconds") or 0) for side in ("cedar", "mathematica")
    )
    if row.get("cedar_error") or row.get("mathematica_timeout"):
        worst = max(worst, 60)
    if worst > 5:
        return {"rounds": 1, "reps": 1, "warm": False}
    if worst > 0.5:
        return {"rounds": 2, "reps": 1, "warm": False}
    return {"rounds": 2, "reps": 3, "warm": True}


def load_store() -> dict:
    if STORE.exists():
        return json.loads(STORE.read_text(encoding="utf-8"))
    return {"format": 1, "runs": {}, "sweeps": {}}


def save_store(store: dict) -> None:
    STORE.parent.mkdir(parents=True, exist_ok=True)
    STORE.write_text(json.dumps(store, indent=1, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")


def machine() -> str:
    """The processor and core count, nothing that identifies the host."""
    chip = platform.processor() or platform.machine()
    if platform.system() == "Darwin":
        chip = subprocess.run(["sysctl", "-n", "machdep.cpu.brand_string"], capture_output=True, text=True).stdout.strip()
    import os
    return f"{chip}, {os.cpu_count()} cores, {platform.system()} {platform.machine()}"


def run_record(version: str) -> dict:
    commit = subprocess.run(["git", "-C", str(ROOT), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    return {
        "mathematica": version,
        "cedar_commit": commit,
        "date": datetime.date.today().isoformat(),
        "machine": machine(),
        "priority": "taskpolicy -b + nice 19 on both sides",
    }


def sweeps(options) -> None:
    cedar.build()
    version = kernel.kernel_version()
    store = load_store()
    run_key = f"{datetime.date.today().isoformat()}"
    store["runs"][run_key] = run_record(version)
    names = [n for n in SWEEPS if not options.only or any(o in n for o in options.only)]
    for name in names:
        _, sizes, title = SWEEPS[name]
        rows, previous = [], None
        session = kernel.Session()
        print(f"{name}: {title}", flush=True)
        for n in sizes[: options.sizes]:
            if not options.no_wait:
                kernel.wait_until_quiet(options.load)
            row = run_size(name, n, sizes, plan_after(previous), options, session)
            row["run"] = run_key
            rows.append(row)
            print("  ", json.dumps({k: row[k] for k in row if k not in ("check_detail",)}), flush=True)
            previous = row
            store["sweeps"][name] = {"title": title, "rows": rows}
            save_store(store)
            slow = max((row.get(s, {}).get("seconds") or 0) for s in ("cedar", "mathematica"))
            if name.startswith("limit_"):
                continue
            if slow > options.stop or row.get("cedar_error") or row.get("mathematica_error") or row.get("mathematica_timeout"):
                break
        session.close()


def workloads(options) -> None:
    from mathematica_workload_run import run
    from mathematica_references import store_references

    version = kernel.kernel_version()
    rows = run(options)
    store = load_store()
    key = f"mathematica-workloads-{datetime.date.today().isoformat()}"
    store["runs"][key] = run_record(version)
    store.setdefault("workloads", {}).update(rows)
    save_store(store)
    if options.store_references:
        store_references(rows, key, store["runs"][key])


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    sweep = commands.add_parser("sweeps", help="run the size sweeps")
    sweep.add_argument("--only", action="append", default=[], help="sweeps whose name contains this")
    sweep.add_argument("--load", type=float, default=8.0, help="wait while the 1-minute load is above this")
    sweep.add_argument("--stop", type=float, default=30.0, help="stop a sweep after a size slower than this (s)")
    sweep.add_argument("--limit", type=float, default=120.0, help="time limit of one call (s)")
    sweep.add_argument("--sizes", type=int, default=None, help="only the first N sizes of each sweep")
    sweep.add_argument("--store", type=Path, default=None, help="write here instead (trial runs)")
    sweep.add_argument("--no-wait", action="store_true", help="do not wait for a quiet machine (tiny trial runs only)")
    table = commands.add_parser("workloads", help="the benchmark workloads that translate")
    table.add_argument("--only", action="append", default=[], help="workload ids containing this")
    table.add_argument("--rounds", type=int, default=2, help="paired rounds (Cedar, then Mathematica)")
    table.add_argument("--repeats", type=int, default=5, help="measured runs per item and round")
    table.add_argument("--load", type=float, default=8.0, help="wait while the 1-minute load is above this")
    table.add_argument("--no-wait", action="store_true", help="do not wait for a quiet machine (trial runs only)")
    table.add_argument("--store-references", action="store_true",
                       help="also write mathematica references into benchmarks/workloads/")
    commands.add_parser("validate", help="check the Mathematica measurement (floor, linearity, whole process)")
    commands.add_parser("report", help="print the stored results as Markdown")
    options = parser.parse_args()
    if options.command == "validate":
        from mathematica_validate import validate
        kernel.wait_until_quiet(8.0)
        result = validate()
        store = load_store()
        store["validation"] = result
        save_store(store)
        print(json.dumps(result, indent=1))
    elif options.command == "workloads":
        workloads(options)
    elif options.command == "sweeps":
        global STORE
        STORE = options.store or STORE
        sweeps(options)
    else:
        from mathematica_report import report
        print(report(load_store()))


if __name__ == "__main__":
    sys.exit(main())
