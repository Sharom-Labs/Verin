# Cedar against Mathematica (measurement design and results, 2026-12-17)

Principle 3 ([principles](principles.md)) asks for speed competitive with
Mathematica and Sage: parity on heavy kernels, ahead through the cache,
resumability, parallelism, and low per-call overhead. Mathematica is now the
primary competitor. This page records how Cedar is compared with it, what was
measured, and what to do about the gaps. The tooling is
`just bench-mathematica` (proposed name); the stored numbers are in
`benchmarks/mathematica/sweeps.json` and, for workloads, as `mathematica`
references in `benchmarks/workloads/` next to the SymPy and symrs ones.

## Status (2026-12-17, paused for the usage reset)

**Done.** Tooling (`just bench-mathematica sweeps | workloads | validate |
report`, files `just/bench_mathematica.py` and `just/mathematica_*.py`, Cedar
side `crates/benchmarks/examples/sweep.rs`), 28 size sweeps
(`just/mathematica_sweeps.py`: expand dense/Fateman/sparse, factor
univariate/Swinnerton-Dyer/multivariate, gcd univariate/multivariate, Gröbner
cyclic-n and katsura-n, det and inverse of symbolic/polynomial/rational
matrices, integrate of rational, Hermite, `xⁿeˣ`, `logⁿx`, solve, series,
the 16 Gruntz thesis limits, and two per-call overhead loops), and Wolfram
translations of 286 of the 446 workloads (`just/mathematica_workloads.py`;
the other 160 are listed with the reason in `UNTRANSLATED`).

**Not done.** No full run yet: the machine stayed at load 40 to 80 all
session, and under `taskpolicy -b` a kernel gets almost no CPU then. So
`benchmarks/mathematica/sweeps.json` and the `mathematica` workload
references do not exist yet, and `validate` has not run. The workload runner
(`workloads`) has not had a trial run.

**Trial rows** (smallest sizes only, `--no-wait`, answers checked equal; not
stored, and too small to count as speed rows):

| Item | Cedar instructions | Mathematica instructions | Verdict |
|---|---:|---:|---|
| expand (x+y+z+1)^20 | 28.7 M | 28.8 M | parity |
| expand (x+y+z+1)^40 (one-off) | 710 M | 200 M | Cedar 3.5× slower |
| factor Swinnerton-Dyer S₃ (degree 8) | 1.9 M | 1.2 M | Cedar 1.6× slower |
| factor multivariate, n = 3 | 9.3 M | 6.0 M | Cedar 1.5× slower |
| gcd multivariate, n = 4 | 8.2 M | 22.4 M | Cedar 2.7× faster |
| Gröbner cyclic-5, grevlex | 16.8 M | 113 M | Cedar 6.7× faster |
| integrate partial fractions, n = 4 | 3.2 M | 55.8 M | Cedar 18× faster |
| integrate (x⁷+1)/(x²+1)⁴ | 2.5 M | 139 M | Cedar 56× faster |
| Gruntz limit 8.2 | 2.4 M | 450 M | Cedar 190× faster |
| loop of 10,000 `cancel((x²−k²)/(x−k))` | 1.84 G | 4.12 G | Cedar 2.2× faster |

Before the trial fixes, Cedar's `determinant` was measured without forcing its
deferred result (now forced); the series, limit, and solve checks had
translation bugs (now fixed, not yet re-run). Expand at size 40 is the first
sign of a heavy-kernel gap: Cedar does 3.5 times the work of Mathematica.

**To resume** (one kernel at a time; the runner waits for load ≤ 8 and no
gate):

1. `CEDAR_MATHEMATICA_NICE_ONLY=1 uv run just/bench_mathematica.py sweeps
   --sizes 2 --no-wait --store /tmp/trial.json` to check every sweep at tiny
   sizes (about a minute of CPU under `nice` only), then the same for
   `workloads --only groebner --rounds 1 --no-wait`.
2. `just bench-mathematica sweeps`, then `just bench-mathematica workloads
   --store-references`, then `just bench-mathematica validate`.
3. `just bench-mathematica report` and paste its tables below, with the
   findings: where Cedar loses, the likely cause, and what to do first.

## How it is measured

**What counts.** The CAS work of one call, in retired instructions, on both
sides; wall time is recorded too, but the machine is shared with several build
lanes, so instructions lead. Neither side counts startup, parsing of the input,
package loading, or printing.

- **Cedar:** the `sweep` example of `cedar-benchmarks` (sizes) and the
  harness's own child mode (workloads): release build, a fresh workspace per
  run, the result cache off, one unmeasured warm-up run, then the measured
  region read with the process's hardware counters (`proc_pid_rusage`), the
  empty-region floor subtracted. Inputs are parsed or built before the region.
  Cedar is single-threaded today.
- **Mathematica (Wolfram Engine 15.0, `$ProcessorCount` 8):** the kernel reads
  its own process-wide counters (all threads) through `ForeignFunctionLoad` of
  `proc_pid_rusage` around each call, so kernel startup (about 13 billion
  instructions, varying by a few hundred million from run to run) never enters
  the number. Each measured call runs after `ClearSystemCache[]` and inside
  `TimeConstrained`; the floor (two counter reads around
  `AbsoluteTiming[Null]`) is subtracted. A warm-up call of the same operation
  on the sweep's smallest size runs first, so package autoloading is not
  counted, matching Cedar's warm-up. Wall time is `AbsoluteTiming`. Cycles per
  second above about 4 GHz show that Mathematica used more than one core.
- **Pairing:** each size runs as a Cedar process, then the same calls in one
  persistent kernel (one kernel per sweep), and again for a second round when
  the size is cheap; medians over all samples.
- **Validation** (`just bench-mathematica validate`): the floor, linearity
  (two and four back-to-back calls in one region cost two and four times one),
  the whole-process count (`/usr/bin/time -l` on a kernel running the call four
  times, minus an empty kernel, divided by four) against the in-kernel count,
  and the A/A spread (max − min over median of identical repeated calls),
  recorded per item as `spread`.
- **Priority:** both sides run under `taskpolicy -b` and `nice -n 19`, and the
  runner waits before each size while the one-minute load is above 8 or a
  `just/gate.py` runs. Background priority puts both sides on the efficiency
  cores, so wall times are comparable with each other but not with numbers
  from a quiet machine.

**Same question, faithful translation.** Inputs are generated once as text and
read by both systems (`just/mathematica_inputs.py`), or, for workloads, built
in Wolfram Language from the Rust programs' own constant tables
(`just/mathematica_workloads.py`), so they cannot drift. Each operation maps
to the closest built-in: `expand` → `Expand`, `factor` → `Factor`, `gcd` →
`PolynomialGCD`, `groebner_basis` → `GroebnerBasis` with the same
`MonomialOrder` and variable order, `determinant` → `Det`, `inverse` →
`Inverse`, `integrate` → `Integrate`, `solve` → `Solve`, `series_expansion`
→ `Series` (the same inclusive order), `limit` → `Limit`. Semantic
differences are recorded per item: Cedar attaches conditions (`det ≠ 0`,
branch-cut guards on antiderivatives) where Mathematica answers the generic
case; Cedar's `integrate` of `1/(a + b x²)` splits `a = 0` and `b = 0`, which
`Integrate` does not.

**Checked answers.** No answer is timed as a win unless it agrees
(`just/mathematica_checks.py`): polynomials and matrices are evaluated exactly
at the same random rational point on both sides (Cedar in its own process),
gcds agree up to a unit, factorizations have the same multiset of (degree,
multiplicity) and the same product, Gröbner bases are equal once made monic,
antiderivatives differentiate back to the integrand on both sides (40 digits
at two points; they may differ by a constant), series have the same terms,
solution sets the same size with every Mathematica solution numerically equal
to one of Cedar's, and limits are equal.

**Verdicts** are "Cedar N× faster" or "N× slower" by instructions. Items
where both sides take well under a second are correctness rows, not speed
rows; totals are over heavy items only.
