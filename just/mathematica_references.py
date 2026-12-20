"""Stores Mathematica's numbers as references next to the SymPy and symrs
ones: a run in `benchmarks/references.json` and a `mathematica` entry on
each workload whose answer was checked equal. Numbers are in-kernel
counter differences with the floor already subtracted, so the run's floor
is 0.
"""

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BENCHMARKS = ROOT / "benchmarks"


def _write(path: Path, value: dict) -> None:
    path.write_text(json.dumps(value, indent=1, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")


def store_references(rows: dict, key: str, run: dict) -> None:
    references_path = BENCHMARKS / "references.json"
    references = json.loads(references_path.read_text(encoding="utf-8"))
    references["runs"][key] = {
        "system": "mathematica",
        "version": run["mathematica"],
        "date": run["date"],
        "floor": {"instructions": 0, "item": "subtracted in the kernel (counter reads around AbsoluteTiming[Null])"},
        "quiet": False,
        "description": (
            "just bench-mathematica workloads: Wolfram Engine, one kernel per program module, each item "
            "set up, warmed up once, then measured after ClearSystemCache[]; retired instructions and "
            "cycles of the whole kernel process (all threads) read in the kernel with proc_pid_rusage "
            "through ForeignFunctionLoad around the call, floor subtracted; median over the samples of "
            f"every round. Machine: {run['machine']}; {run['priority']}. Verin commit {run['verin_commit'][:12]}. "
            "Only workloads whose answer was checked equal to Verin's carry a reference; see "
            "docs/design/mathematica-comparison.md for the translations."
        ),
    }
    _write(references_path, references)
    for path in sorted((BENCHMARKS / "workloads").glob("*.json")):
        content = json.loads(path.read_text(encoding="utf-8"))
        changed = False
        for workload in content["workloads"]:
            row = rows.get(workload["id"])
            if not row or row.get("check") is not True or not row.get("mathematica", {}).get("instructions"):
                continue
            workload.setdefault("references", {})["mathematica"] = {
                "run": key,
                "instructions": int(row["mathematica"]["instructions"]),
                "seconds": row["mathematica"]["seconds"],
            }
            changed = True
        if changed:
            _write(path, content)
