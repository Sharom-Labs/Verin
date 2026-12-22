# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Verin against Mathematica (`just bench-mathematica`): size sweeps of
heavy kernels, Gruntz limits, and per-call overhead loops, measured on
both sides in retired instructions (CAS work only) and wall time, with
each answer checked against the other.

    uv run just/bench_mathematica.py sweeps [--only NAME]... [--load 8]
    uv run just/bench_mathematica.py report
    uv run just/bench_mathematica.py scaling-report
    uv run just/bench_mathematica.py scaling-pass [--only NAME]... --store PATH

Each size runs in paired rounds (a Verin process and a persistent kernel),
at reduced priority. A running gate delays all measurements. A sweep stops after the first size where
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
from contextlib import contextmanager
from pathlib import Path

import mathematica_verin as verin
import mathematica_kernel as kernel
from mathematica_checks import check_code
from mathematica_sweeps import SWEEPS
from machine_lock import machine_lock

ROOT = Path(__file__).resolve().parent.parent
STORE = ROOT / "benchmarks" / "mathematica" / "sweeps.json"


def median(values):
    values = [v for v in values if v is not None]
    return statistics.median(values) if values else None


def wolfram_script(item: dict, warm: dict | None, verin_result: dict, reps: int, limit: float, stop: float) -> str:
    lines = []
    if warm is not None:
        # Package loading and first-call costs, on the sweep's smallest size.
        lines.append(f"Block[{{}}, {warm['setup']} TimeConstrained[{warm['body']}, {limit}]];")
    lines.append(item["setup"])
    lines.append(f"{{samples, r}} = verinMeasure[{item['body']}, {reps}, 0, {limit}, {stop}];")
    lines.append(f'If[r === $Aborted, ok = Missing["timeout"]; detail = "", '
                 f'TimeConstrained[({check_code(item["check"], item, verin_result)}), {limit}, '
                 '(ok = False; detail = "check timeout")]];')
    reference = ""
    if item.get("store_reference"):
        value = "Normal[r]" if item["check"] == "series" else "r"
        # Keep the independent answer even if Verin could not match it.
        reference = (f', "reference" -> If[r =!= $Aborted && r =!= $Failed, '
                     f'ToString[{value}, InputForm, PageWidth -> Infinity], Null]')
    lines.append('verinEmit[<|"samples" -> samples, "ok" -> If[MissingQ[ok], ToString[ok], TrueQ[ok]], '
                 '"detail" -> StringTake[ToString[detail], UpTo[400]], "leaf_count" -> LeafCount[r]'
                 f'{reference}|>];')
    script = "\n".join(lines)
    if symbols := item.get("local_symbols"):
        # Checks can assign a temporary such as `c`, used as an unknown
        # in a later workload in this same kernel.
        script = f"Block[{{{', '.join(symbols)}}},\n{script}];"
    return script


def side_summary(samples: list[dict], key_seconds: str) -> dict:
    counts = [s.get("instructions") for s in samples if s.get("instructions") is not None]
    middle = median(counts)
    seconds = [s[key_seconds] for s in samples if s.get(key_seconds) is not None]
    return {
        "instructions": middle,
        "seconds": median(seconds),
        "wall_range": [min(seconds), max(seconds)] if len(seconds) > 1 else None,
        "samples": len(samples),
        # A/A noise: (max - min) / median of repeated identical runs.
        "spread": (max(counts) - min(counts)) / middle if len(counts) > 1 and middle else None,
    }


def run_size(name: str, n, sizes: list, plan: dict, options, session) -> dict:
    build, _, _ = SWEEPS[name]
    item = build(n)
    warm = build(sizes[0]) if sizes and n == sizes[0] else None
    return {"n": n, **run_pair(item, warm, plan, options, session,
                               executable=options.executable)}


def run_pair(item, warm, plan, options, session, *, executable=None) -> dict:
    verin_samples, wolfram_samples, checks, row = [], [], [], {}
    for _ in range(plan["rounds"]):
        with kernel.measurement(None if options.no_wait else options.load):
            request = dict(item["verin"], repeats=plan["reps"], warm_up=plan["warm"],
                           call_timeout=options.limit)
            timeout = options.verin_timeout or options.limit * (plan["reps"] + 1) + 30
            result = (verin.run(request, timeout=timeout) if executable is None
                      else verin.run(request, timeout=timeout, executable=executable))
            if result.get("error"):
                row["verin_error"] = str(result["error"])[:300]
            else:
                floor = median(result["floor_instructions"])
                verin_samples += [
                    {"instructions": max(0, i - floor) if i is not None and floor is not None else None,
                     "seconds": w / 1e9}
                    for i, w in zip(result["instructions"], result["wall_nanoseconds"])
                ]
                row["verin_result_length"] = len(result.get("result") or "")
            script = wolfram_script(item, warm, result, plan["reps"], options.limit, options.stop)
            output = (session.run(script, timeout=options.limit * (plan["reps"] + 2) + 600) or [{"error": "no output"}])[-1]
            if "error" in output:
                detail = output.get("diagnostic") or output.get("stdout", "")
                row["mathematica_error"] = output["error"] + " " + detail[-300:]
                break
            wolfram_samples += [s for s in output["samples"] if not s["aborted"]]
            checks.append(output["ok"])
            row["check_detail"] = output["detail"]
            row["mathematica_leaf_count"] = output.get("leaf_count")
            if output.get("reference") is not None:
                row.setdefault("mathematica_reference", output["reference"])
            if any(s.get("aborted") for s in output["samples"]):
                row["mathematica_timeout"] = options.limit
            if result.get("error"):
                break
    row["check"] = (True if len(checks) == plan["rounds"] and all(c is True for c in checks)
                    and not any(k.endswith(("_error", "_timeout")) for k in row)
                    else next((c for c in checks if c is not True), False))
    row["verin"] = side_summary(verin_samples, "seconds")
    row["mathematica"] = side_summary(wolfram_samples, "seconds")
    row["mathematica"]["cycles"] = median([s.get("cycles") for s in wolfram_samples])
    return row


def plan_after(row: dict | None) -> dict:
    if row is None:
        return {"rounds": 2, "reps": 3, "warm": True}
    worst = max(
        (row.get(side, {}).get("seconds") or 0) for side in ("verin", "mathematica")
    )
    if row.get("verin_error") or row.get("mathematica_timeout"):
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


@contextmanager
def update_store():
    """Reload under the writer lock; callers update only rows they own."""
    with machine_lock("mathematica-store"):
        store = load_store()
        yield store
        _write_store(store)


def _write_store(store: dict) -> None:
    STORE.parent.mkdir(parents=True, exist_ok=True)
    pending = STORE.with_name(STORE.name + ".tmp")
    pending.write_text(json.dumps(store, indent=1, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    pending.replace(STORE)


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
        "verin_commit": commit,
        "date": datetime.date.today().isoformat(),
        "machine": machine(),
        "priority": kernel.PRIORITY,
    }


def sweep_point(text: str) -> tuple[str, int]:
    name, _, number = text.partition(":")
    try:
        n = int(number)
        if n in SWEEPS[name][1]:
            return name, n
    except (ValueError, KeyError):
        pass
    raise argparse.ArgumentTypeError(f"unknown sweep point {text!r}; use NAME:SIZE")


def store_point(name, title, row, run_key, record):
    with update_store() as store:
        store["runs"][run_key] = record
        stored = store["sweeps"].setdefault(name, {"title": title, "rows": []})
        rows = {old["n"]: old for old in stored["rows"]}
        rows[row["n"]] = {**row, "run": run_key}
        stored["rows"] = [rows[n] for n in sorted(rows)]


def retry_points(options, run_key, record):
    """Retry selected outliers without running or replacing their neighbors."""
    session_type = kernel.ScriptSession if options.script_kernel else kernel.Session
    with session_type() as session:
        for name, n in dict.fromkeys(options.point):
            _, _, title = SWEEPS[name]
            print(f"{name}[{n}]: {title}", flush=True)
            row = run_size(name, n, [], {"rounds": 1, "reps": 1, "warm": False}, options, session)
            store_point(name, title, row, run_key, record)
            print("  ", json.dumps(row), flush=True)


def comparison_setup(command, revision=None):
    # Do not let a new comparison build or start a kernel during a sample.
    with kernel.measurement():
        if revision is None:
            verin.build()
            revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
        version = kernel.kernel_version()
    stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H%M%S.%fZ")
    return f"{command}-{stamp}", {**run_record(version), "verin_commit": revision}


def sweeps(options) -> None:
    run_key, record = comparison_setup("retry" if options.point else "sweeps", options.revision)
    if options.point:
        retry_points(options, run_key, record)
        return
    names = [n for n in SWEEPS if not options.only or any(o in n for o in options.only)]
    session_type = kernel.ScriptSession if options.script_kernel else kernel.Session
    for name in names:
        _, sizes, title = SWEEPS[name]
        previous = None
        with session_type() as session:
            print(f"{name}: {title}", flush=True)
            for n in sizes[: options.sizes]:
                row = run_size(name, n, sizes, plan_after(previous), options, session)
                store_point(name, title, row, run_key, record)
                print("  ", json.dumps({k: row[k] for k in row if k != "check_detail"}), flush=True)
                previous = row
                slow = max((row.get(s, {}).get("seconds") or 0) for s in ("verin", "mathematica"))
                if name.startswith("limit_"):
                    continue
                if slow > options.stop or row.get("verin_error") or row.get("mathematica_error") or row.get("mathematica_timeout"):
                    break


def workloads(options) -> None:
    from mathematica_workload_run import run
    from mathematica_references import store_references

    key, record = comparison_setup("mathematica-workloads")
    rows = run(options)
    with update_store() as store:
        store["runs"][key] = record
        store.setdefault("workloads", {}).update({label: {**row, "run": key} for label, row in rows.items()})
    if options.store_references:
        with machine_lock("mathematica-store"):
            store_references(rows, key, record)


def save_scaling_pass(key, record):
    with update_store() as store:
        store.setdefault("scaling_passes", {})[key] = record


def real_workloads(options) -> None:
    from mathematica_real_workloads import CASES, build_item

    cases = [case for case in CASES if not options.only
             or any(pattern in case["name"] or pattern == case["operation"] for pattern in options.only)]
    if not cases:
        raise SystemExit("no real workloads selected")
    references = (json.loads(options.references.read_text(encoding="utf-8"))["answers"]
                  if options.references else {})
    if references and any(case["name"] not in references for case in cases):
        raise SystemExit("a selected workload has no stored answer")
    if options.executable:
        with kernel.measurement(None if options.no_wait else options.load):
            record = run_record(kernel.kernel_version())
        record["verin_commit"] = options.revision
    else:
        _, record = comparison_setup("real-workloads")
    plan = {"rounds": options.rounds, "reps": options.repeats, "warm": True}
    rows = {}
    with kernel.Session() as session:
        for case in cases:
            name = case["name"]
            item = dict(build_item(case), store_reference=True)
            row = run_pair(item, item, plan, options, session, executable=options.executable)
            row.update(operation=case["operation"], source=case["source"])
            if references:
                # InputForm is intentionally a strict fixture comparison;
                # the in-kernel check still compares mathematical answers.
                row["stored_answer_matches"] = references[name] == row.get("mathematica_reference")
                row["check"] = row["check"] is True and row["stored_answer_matches"]
            if row["check"] is True:
                row["ms_lost"] = (row["verin"]["seconds"] - row["mathematica"]["seconds"]) * 1000
            rows[name] = row
            options.output.write_text(json.dumps({"run": record, "workloads": rows}, indent=2) + "\n",
                                      encoding="utf-8")
            print(name, row.get("ms_lost", row.get("check_detail", row["check"])), flush=True)
    print("Checked ranking (Verin minus Mathematica, ms):")
    for name, row in sorted(rows.items(), key=lambda entry: -entry[1].get("ms_lost", -float("inf"))):
        if "ms_lost" in row:
            print(f"{row['ms_lost']:+10.3f}  {name}")


def main() -> None:
    global STORE
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    sweep = commands.add_parser("sweeps", help="run the size sweeps")
    sweep.add_argument("--only", action="append", default=[], help="sweeps whose name contains this")
    sweep.add_argument("--load", type=float, default=8.0, help="wait while the 1-minute load is above this")
    sweep.add_argument("--stop", type=float, default=30.0, help="stop a sweep after a size slower than this (s)")
    sweep.add_argument("--limit", type=float, default=120.0, help="time limit of one call (s)")
    sweep.add_argument("--point", action="append", type=sweep_point, default=[],
                       help="retry a single NAME:SIZE, preserving other stored sizes (repeatable)")
    sweep.add_argument("--verin-timeout", type=float, help="override the Verin process timeout in seconds")
    sweep.add_argument("--sizes", type=int, default=None, help="only the first N sizes of each sweep")
    sweep.add_argument("--script-kernel", action="store_true", help="use a fresh script-mode kernel each round")
    sweep.add_argument("--executable", type=Path, help="use this prebuilt release sweep binary")
    sweep.add_argument("--revision", help="revision of the prebuilt sweep binary")
    sweep.add_argument("--store", type=Path, default=None, help="write here instead (trial runs)")
    sweep.add_argument("--no-wait", action="store_true", help="ignore load (still wait for gates)")
    table = commands.add_parser("workloads", help="the benchmark workloads that translate")
    table.add_argument("--only", action="append", default=[], help="workload ids containing this")
    table.add_argument("--rounds", type=int, default=2, help="paired rounds (Verin, then Mathematica)")
    table.add_argument("--repeats", type=int, default=5, help="measured runs per item and round")
    table.add_argument("--load", type=float, default=8.0, help="wait while the 1-minute load is above this")
    table.add_argument("--no-wait", action="store_true", help="ignore load (still wait for gates)")
    table.add_argument("--store", type=Path, default=None, help="write here instead of the default store")
    table.add_argument("--store-references", action="store_true",
                       help="also write mathematica references into benchmarks/workloads/")
    scaling = commands.add_parser("scaling-pass", help="compare at approximately one Mathematica second")
    scaling.add_argument("--only", action="append", default=[], help="sweep family names containing this")
    scaling.add_argument("--load", type=float, default=8.0, help="wait above this one-minute load")
    scaling.add_argument("--no-wait", action="store_true", help="ignore load (still wait for gates)")
    scaling.add_argument("--allow-gates", action="store_true",
                         help="allow measurements during gates but keep the per-sample lock")
    scaling.add_argument("--resume", action="store_true", help="continue with the remaining budget from the latest pass")
    build_source = scaling.add_mutually_exclusive_group()
    build_source.add_argument("--prebuilt", action="store_true", help="use the existing release sweep example from this revision")
    build_source.add_argument("--executable", type=Path, help="use a pinned release sweep build")
    scaling.add_argument("--revision", help="revision of the pinned executable (required with --executable)")
    scaling.add_argument("--store", type=Path, required=True, help="working copy of the stored sweep results")
    scaling_report = commands.add_parser("scaling-report", help="rank local slopes and crossover risk")
    scaling_report.add_argument("--store", type=Path, help="use this results file instead of the default")


    real = commands.add_parser("real-workloads", help="paired cases from the SymPy and Verin test suites")
    real.add_argument("--output", type=Path, required=True, help="write local paired results here")
    real.add_argument("--references", type=Path, help="check against stored Mathematica answers too")
    real.add_argument("--only", action="append", default=[], help="match workload name or exact operation")
    real.add_argument("--rounds", type=int, default=3)
    real.add_argument("--repeats", type=int, default=5)
    real.add_argument("--limit", type=float, default=60.0)
    real.add_argument("--stop", type=float, default=60.0)
    real.add_argument("--load", type=float, default=8.0)
    real.add_argument("--no-wait", action="store_true")
    real.add_argument("--verin-timeout", type=float, default=150.0)
    real.add_argument("--executable", type=Path, help="compare a pinned sweep build")
    real.add_argument("--revision", help="Verin revision of a pinned build")
    real_simplify = commands.add_parser("real-simplify", help="matched-domain pairs from the captured simplify corpus")
    real_simplify.add_argument("--output", type=Path, required=True, help="shared local file accounting for the 1-hour cap")
    real_simplify.add_argument("--executable", type=Path, required=True, help="pinned sweep build")
    real_simplify.add_argument("--revision", required=True, help="source revision of the pinned build")
    real_simplify.add_argument("--only", action="append", default=[], help="match a family, call ID or source path")
    real_simplify.add_argument("--repeats", type=int, choices=range(1, 5), default=3)
    real_simplify.add_argument("--load", type=float, default=8.0)
    real_simplify.add_argument("--script-kernel", action="store_true", help="fresh script-mode Wolfram kernel for each call")
    real_simplify.add_argument("--mathematica-from", help="reuse matching Mathematica timings, but audit new answers")
    real_simplify.add_argument("--refresh-audit", action="store_true", help="recheck saved answers without rerunning timings")
    real_simplify.add_argument("--retry-errors", action="store_true", help="retry transport errors, charging the same cap")
    real_simplify_report = commands.add_parser("real-simplify-report", help="rank saved simplify pairs, separated by domain evidence")
    real_simplify_report.add_argument("output", type=Path, help="read the shared local measurement file")
    wall = commands.add_parser("wall-report", help="rank checked wall losses outside observed noise")
    wall.add_argument("--store", type=Path, help="results file with repeated wall samples")
    validate = commands.add_parser("validate", help="check the counters and timing boundary")
    report_parser = commands.add_parser("report", help="print the stored results as Markdown")
    report_parser.add_argument("--ranked", action="store_true", help="rank checked slowdowns by instructions")
    for command in (validate, report_parser):
        command.add_argument("--store", type=Path, help="use this results file instead of the default")
    options = parser.parse_args()
    if options.command == "sweeps":
        if bool(options.executable) != bool(options.revision):
            parser.error("--executable and --revision are required together")
        if options.executable:
            options.executable = options.executable.resolve(strict=True)
        if options.point and (options.only or options.sizes is not None):
            parser.error("--point cannot be combined with --only or --sizes")
        if options.verin_timeout is not None and not 0 < options.verin_timeout < float("inf"):
            parser.error("--verin-timeout must be a positive finite number of seconds")
    STORE = getattr(options, "store", None) or STORE
    if options.command == "real-simplify-report":
        from mathematica_real_simplify import report
        report(options.output)
        return
    if options.command == "real-simplify":
        from mathematica_real_simplify import run
        options.executable = options.executable.resolve(strict=True)
        run(options)
        return
    if options.command == "scaling-report":
        from mathematica_scaling import report
        print(report(load_store()), end="")
        return
    if options.command == "scaling-pass":
        if bool(options.executable) != bool(options.revision):
            parser.error("--executable and --revision are required together")
        if options.executable:
            options.executable = options.executable.resolve(strict=True)
        from mathematica_scaling_run import run
        run(options, load_store=load_store, store_point=store_point, save_pass=save_scaling_pass,
            run_record=run_record, side_summary=side_summary)
        return
    if options.command == "wall-report":
        from mathematica_report import wall_gaps
        print(wall_gaps(load_store()), end="")
        return
    if options.command == "report":
        from mathematica_report import ranked_gaps, report
        print((ranked_gaps if options.ranked else report)(load_store()), end="")
        return
    if options.command == "validate":
        from mathematica_validate import validate
        result = validate()
        with update_store() as store:
            store["validation"] = result
        print(json.dumps(result, indent=1))
    elif options.command == "workloads":
        workloads(options)
    elif options.command == "real-workloads":
        if bool(options.executable) != bool(options.revision):
            parser.error("--executable and --revision must be supplied together")
        if min(options.rounds, options.repeats) < 1:
            parser.error("--rounds and --repeats must be positive")
        real_workloads(options)
    else:
        sweeps(options)


if __name__ == "__main__":
    sys.exit(main())
