"""Local scaling fits and target selection for checked size sweeps."""

from dataclasses import dataclass
from math import exp, gcd, isfinite, log
from statistics import mean


# Near enough to compare without remeasuring a stored point.
NEAR = (0.75, 1.5)
CALL_LIMIT = 10.0
SIDES = ("verin", "mathematica")


def positive(value):
    return isinstance(value, (int, float)) and not isinstance(value, bool) and isfinite(value) and value > 0


def sized(name):
    # Gruntz's n is a case index, not input size.
    return not name.startswith("limit_")


def under_cap(row):
    """Historical sweeps allowed longer calls; don't fit those in a capped pass."""
    return all(not positive(t) or t <= CALL_LIMIT for t in (row.get(s, {}).get('seconds') for s in SIDES))


def samples(rows, metric):
    """Exactly three distinct checked sizes, with a usable value on both sides."""
    by_size = {r["n"]: r for r in rows if positive(r.get("n")) and r.get("check") is True
               and all(positive(r.get(s, {}).get(metric)) for s in SIDES)}
    return [by_size[n] for n in sorted(by_size)[-3:]]


def slope(xs, ys):
    xbar = mean(xs)
    return sum((x - xbar) * y for x, y in zip(xs, ys, strict=True)) / sum((x - xbar)**2 for x in xs)


@dataclass(frozen=True)
class Fit:
    sizes: tuple
    verin: float
    mathematica: float
    log_ratio: float             # fitted at the largest size
    log_crossing: float | None  # outside the fit range is an extrapolation

    @property
    def steeper(self):
        return self.verin - self.mathematica > 1e-12

    @property
    def risk(self):
        if not self.steeper:
            return (2, 0)
        if self.log_ratio >= 0:
            return (0, -self.log_ratio)
        return (1, self.log_crossing - log(self.sizes[-1]))


def fit(rows, metric):
    points = samples(rows, metric)
    if len(points) < 3:
        return None
    sizes = tuple(r["n"] for r in points)
    xs = [log(n) for n in sizes]
    av, am = ([log(r[s][metric]) for r in points] for s in SIDES)
    v, m = slope(xs, av), slope(xs, am)
    ratio = mean(av) - mean(am) + (v - m) * (xs[-1] - mean(xs))
    cross = xs[-1] - ratio / (v - m) if abs(v - m) > 1e-12 else None
    return Fit(sizes, v, m, ratio, cross)


def mathematica_points(rows):
    return {r["n"]: r["mathematica"]["seconds"] for r in rows if positive(r.get("n"))
            and not any(r.get(k) for k in ("mathematica_timeout", "mathematica_error"))
            and positive(r.get("mathematica", {}).get("seconds"))}


def nearest(rows):
    points = mathematica_points(rows)
    return min(points, key=lambda n: (not NEAR[0] <= points[n] <= NEAR[1],
                                      abs(log(points[n])), n)) if points else None


def target(rows, ladder):
    """Choose the next unmeasured size, or return a reason for stopping."""
    points = mathematica_points(rows)
    n = nearest(rows)
    if n is not None and NEAR[0] <= points[n] <= NEAR[1]:
        return None, "near target (stored pair)"
    tried = {r["n"] for r in rows}
    step = gcd(*ladder)
    candidates = [n for n in ladder if n not in tried]
    if not points:
        return (candidates[0], "seed") if candidates else (None, "size ladder exhausted")
    below = [n for n in points if points[n] < 1]
    above = [n for n in points if points[n] >= 1]
    if above:
        hi = min(above)
        lower = [n for n in below if n < hi]
        if not lower:
            smaller = [n for n in candidates if n < hi]
            return (smaller[-1], "bracket below") if smaller else (None, "no smaller safe size")
        lo = max(lower)
        # Interpolate between the bounding observations, never remeasure a size.
        x = log(lo) + (log(hi) - log(lo)) * (-log(points[lo])) / log(points[hi] / points[lo])
        interior = [n for n in candidates if lo < n < hi]
        if not interior:
            # Matrix dimensions (and other integer sizes) can be measured
            # within the declared ladder's bounds even between its rungs.
            guess = min(hi - step, max(lo + step, round(exp(x) / step) * step))
            if lo < guess < hi and guess not in tried:
                return guess, "interpolate"
            return None, "target bracketed by stored sizes"
        return min(interior, key=lambda n: abs(log(n) - x)), "interpolate"
    top = max(points)
    # Censored calls are not fit points. They do bound the next safe
    # probe: never jump above a size that already used the call budget.
    capped = [r['n'] for r in rows if r['n'] > top and (
        r.get('mathematica_timeout') or r.get('mathematica_error') == 'kernel timeout')]
    if capped:
        ceiling = min(capped)
        interior = [n for n in candidates if top < n < ceiling]
        guess = round(exp((log(top) + log(ceiling)) / 2) / step) * step
        if top < guess < ceiling and guess not in tried:
            return guess, "bisect below capped probe"
        if interior:
            return interior[-1], "bisect below capped probe"
        return None, "target not reached below capped probe"
    higher = [n for n in candidates if n > top]
    if not higher:
        return None, "size ladder exhausted below 1 s"
    # A local fit can shorten the next step, but never jump past the next
    # rung based on an extrapolation.
    last = sorted(points)[-3:]
    if len(last) >= 2:
        xs, ys = [log(n) for n in last], [log(points[n]) for n in last]
        growth = slope(xs, ys)
        if growth > 0:
            estimate = mean(xs) - mean(ys) / growth
            if log(top) < estimate < log(higher[0]):
                guess = round(exp(estimate) / step) * step
                if top < guess < higher[0] and guess not in tried:
                    return guess, "shorten next step using Mathematica slope"
    return higher[0], "next size"


def _value(value):
    return "—" if not positive(value) else f"{value:.4g}"


def _fit_columns(result):
    if result is None:
        return "— | — | — | — | insufficient data"
    cross = result.log_crossing
    crossing = ("—" if cross is None else f"exp({cross:.3g})" if abs(cross) > 699
                else f"{exp(cross):.4g}")
    if result.steeper:
        risk = "**steeper; already behind**" if result.log_ratio >= 0 else "**steeper; future crossover**"
    else:
        risk = "not steeper"
    return f"{', '.join(map(str, result.sizes))} | {result.verin:.3f} | {result.mathematica:.3f} | {crossing} | {risk}"


def report(store):
    analyses = []
    sweeps = store.get("sweeps", {})
    passes = store.get("scaling_passes", {})
    families = set(sweeps).union(*(p["families"] for p in passes.values()))
    for name in families:
        if not sized(name):
            continue
        rows = sweeps.get(name, {}).get("rows", [])
        eligible = [r for r in rows if under_cap(r)] if passes else rows
        time, instructions = (fit(eligible, metric) for metric in ("seconds", "instructions"))
        risks = [f.risk for f in (time, instructions) if f is not None]
        analyses.append((min(risks, default=(3, 0)), name, time, instructions, rows))
    out = ["# Scaling against Mathematica", "",
           "Log–log least-squares slopes over the largest three checked sizes with both values. "
           "The 1 s column uses the closest completed Mathematica observation (0.75–1.5 s is near). "
           "Unverified Verin results are not compared. In a capped pass, historical values beyond the "
           "call limit are not used as fit points. Stored points may come from different runs.", "",
           "Steeper fits already behind rank first, then future crossings nearest the fitted "
           "range (crossover size divided by its largest fitted size). These are local fits, "
           "not asymptotic complexity claims.", "",
           "| Family | Size near 1 s | Verin s | Mathematica s | Metric | Fitted sizes | Verin slope | Mathematica slope | Crossover size | Risk |",
           "|---|---:|---:|---:|---|---|---:|---:|---:|---|"]
    for _, name, time, instructions, rows in sorted(analyses):
        n = nearest(rows)
        row = next((r for r in rows if r["n"] == n), {})
        m = row.get("mathematica", {}).get("seconds")
        v = row.get("verin", {}).get("seconds") if row.get("check") is True else None
        size = "—" if n is None else str(n) if NEAR[0] <= m <= NEAR[1] else f"{n} (off target)"
        deadline = row.get("scaling_verin_timeout")
        if deadline:
            verin_time = f">{deadline:g} s (call cap)"
        elif passes and positive(v) and v > CALL_LIMIT:
            verin_time = f">{CALL_LIMIT:g} s (historical)"
        else:
            verin_time = _value(v)
        out.append(f"| `{name}` | {size} | {verin_time} | {_value(m)} | wall | {_fit_columns(time)} |")
        out.append(f"| | | | | instructions | {_fit_columns(instructions)} |")
    for key, run in sorted(passes.items()):
        used = run['seconds']
        cap = run['cap_seconds']
        out += ["", f"## Pass `{key}`: {used:.1f} / {cap:g} s of measurement wall time", ""]
        out += [f"- `{name}`: {reason}" for name, reason in run['families'].items()]
    return "\n".join(out) + "\n"
