"""Markdown tables of the stored Verin-against-Mathematica results
(`benchmarks/mathematica/sweeps.json`), for
docs/design/mathematica-comparison.md.

Verdicts are by retired instructions, as "N× faster" or "N× slower" for
Verin. A wall-time verdict that disagrees is flagged. Mathematica's
cycles per second above 4 GHz mean it ran on more than one core.
"""

HEAVY_SECONDS = 1.0


def thousands(value) -> str:
    return "–" if value is None else f"{int(value):,}"


def seconds(value) -> str:
    if value is None:
        return "–"
    if value >= 1:
        return f"{value:,.2f} s"
    if value >= 1e-3:
        return f"{value * 1e3:,.1f} ms"
    return f"{value * 1e6:,.0f} µs"


def verdict(verin, mathematica) -> str:
    if not verin or not mathematica:
        return "–"
    ratio = mathematica / verin
    if 0.9 <= ratio <= 1.1:
        return "parity"
    return f"Verin {ratio:,.1f}× faster" if ratio > 1 else f"Verin {1 / ratio:,.1f}× slower"


def _flags(row: dict) -> str:
    flags = []
    c, m = row.get("verin", {}), row.get("mathematica", {})
    by_instructions = (m.get("instructions") or 0) > (c.get("instructions") or 0)
    if c.get("seconds") and m.get("seconds"):
        by_wall = m["seconds"] > c["seconds"]
        if by_wall != by_instructions and max(c["seconds"], m["seconds"]) > 0.05:
            flags.append("wall disagrees")
    if m.get("cycles") and m.get("seconds") and m["cycles"] / m["seconds"] > 4e9:
        flags.append(f"Mathematica ~{m['cycles'] / m['seconds'] / 3.0e9:.1f} cores")
    if row.get("verin_error"):
        flags.append("Verin: " + row["verin_error"][:60].replace("|", "/"))
    if row.get("mathematica_timeout"):
        flags.append("Mathematica timed out")
    check = row.get("check")
    if check is not True:
        flags.append(f"check: {check} {str(row.get('check_detail', ''))[:80]}".replace("|", "/"))
    return "; ".join(flags)


def sweep_tables(store: dict) -> str:
    out = []
    for name, sweep in store.get("sweeps", {}).items():
        out.append(f"#### {name}: {sweep['title']}\n")
        out.append("| n | Verin instructions | Verin time | Mathematica instructions | Mathematica time | Verdict | Notes |")
        out.append("|---:|---:|---:|---:|---:|---|---|")
        for row in sweep["rows"]:
            c, m = row.get("verin", {}), row.get("mathematica", {})
            out.append(
                f"| {row['n']} | {thousands(c.get('instructions'))} | {seconds(c.get('seconds'))} | "
                f"{thousands(m.get('instructions'))} | {seconds(m.get('seconds'))} | "
                f"{verdict(c.get('instructions'), m.get('instructions')) if row.get('check') is True else '–'} | {_flags(row)} |"
            )
        out.append("")
    return "\n".join(out)


def workload_table(store: dict) -> str:
    rows = store.get("workloads", {})
    measured = {k: v for k, v in rows.items() if "verin" in v}
    def slowest(item):
        row = item[1]
        return -max(row["verin"].get("seconds") or 0, row["mathematica"].get("seconds") or 0)
    out = ["| Workload | Verin instructions | Verin time | Mathematica instructions | Mathematica time | Verdict | Check | Notes |",
           "|---|---:|---:|---:|---:|---|---|---|"]
    heavy_c = heavy_m = 0
    counted = set()
    for key, row in sorted(measured.items(), key=slowest):
        c, m = row["verin"], row["mathematica"]
        heavy = max(c.get("seconds") or 0, m.get("seconds") or 0) >= HEAVY_SECONDS
        program = row.get("function", key)
        if heavy and row.get("check") is True and c.get("instructions") and m.get("instructions") and program not in counted:
            counted.add(program)
            heavy_c += c["instructions"]
            heavy_m += m["instructions"]
        short = key.rsplit(":", 1)[-1] if "bench" in key else key.split("::")[-1]
        out.append(
            f"| {'**' if heavy else ''}{short}{'**' if heavy else ''} | {thousands(c.get('instructions'))} | "
            f"{seconds(c.get('seconds'))} | {thousands(m.get('instructions'))} | {seconds(m.get('seconds'))} | "
            f"{verdict(c.get('instructions'), m.get('instructions')) if row.get('check') is True else '–'} | {row.get('check')} | "
            f"{(row.get('notes') or '')[:80]} {str(row.get('check_detail') or '')[:60] if row.get('check') is not True else ''} |"
        )
    untranslated = {}
    for key, row in rows.items():
        if "untranslated" in row:
            untranslated.setdefault(row["untranslated"], []).append(key)
    summary = [f"Distinct heavy programs (either side ≥ {HEAVY_SECONDS:g} s, checked equal): Verin {thousands(heavy_c)} "
               f"instructions, Mathematica {thousands(heavy_m)}: {verdict(heavy_c, heavy_m)}.", ""]
    summary.append("| Not translated | Workloads |")
    summary.append("|---|---:|")
    for reason, keys in sorted(untranslated.items(), key=lambda item: -len(item[1])):
        summary.append(f"| {reason} | {len(keys)} |")
    return "\n".join(summary + [""] + out)


def report(store: dict) -> str:
    runs = "\n".join(f"- `{key}`: {run}" for key, run in store.get("runs", {}).items())
    return f"Runs:\n\n{runs}\n\n### Sweeps\n\n{sweep_tables(store)}\n### Workloads\n\n{workload_table(store)}\n"


def ranked_gaps(store: dict) -> str:
    """Largest verified instruction gaps, with wall times from the same pair."""
    rows = [(f"{name}[{row['n']}]", row)
            for name, sweep in store.get("sweeps", {}).items() for row in sweep["rows"]]
    rows.extend(sorted(store.get("workloads", {}).items()))
    ranked = []
    seen = set()
    for label, row in rows:
        if row.get("check") is not True or any(k in row for k in (
            "verin_error", "verin_timeout", "mathematica_error", "mathematica_timeout",
        )):
            continue
        c, m = row.get("verin", {}), row.get("mathematica", {})
        ci, mi = c.get("instructions"), m.get("instructions")
        ct, mt = c.get("seconds"), m.get("seconds")
        if not ci or not mi or ci <= mi or ct is None or mt is None:
            continue
        verin_run = row.get("run", "–")
        mathematica_run = row.get("mathematica_run", verin_run)
        key = row.get("function", label), verin_run, mathematica_run
        if key not in seen:
            seen.add(key)
            ranked.append((ci / mi, label, ct * 1000, mt * 1000, verin_run, mathematica_run))
    out = ["| Rank | Case | Verin ms | Mathematica ms | Instructions V/M | Verin run | Mathematica run |",
           "|---:|---|---:|---:|---:|---|---|"]
    for rank, (ratio, label, ct, mt, vrun, mrun) in enumerate(sorted(ranked, key=lambda r: (-r[0], r[1])), 1):
        out.append(f"| {rank} | `{label}` | {ct:,.4g} | {mt:,.4g} | {ratio:,.4g}× | `{vrun}` | `{mrun}` |")
    return "\n".join(out) + "\n"
