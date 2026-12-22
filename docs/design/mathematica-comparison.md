# Verin against Mathematica (measurement design and results, 2026-12-17)

Principle 3 ([principles](principles.md)) asks for speed competitive with
Mathematica and Sage: parity on heavy kernels, ahead through the cache,
resumability, parallelism, and low per-call overhead. Mathematica is now the
primary competitor. This page records how Verin is compared with it, what was
measured, and what to do about the gaps. The tooling is
`just bench-mathematica`; use `--store` to keep results under `target/`.
Verified workload numbers can optionally be exported as Mathematica references.

## Running the comparison

The Wolfram Engine is used locally; neither measurements nor version discovery
contact a remote comparison service. Run the commands in order:

```sh
just bench-mathematica validate --store target/mathematica.json
just bench-mathematica sweeps --store target/mathematica.json
just bench-mathematica workloads --store target/mathematica.json
just bench-mathematica report --store target/mathematica.json
```

The workload report distinguishes untranslated items and failed checks from
checked speed comparisons. Synthetic size sweeps show scaling, not usage
frequency. For a smoke run, select one sweep with `--only` and `--sizes 1`,
or use `workloads --only TimeLUsolve --rounds 1 --repeats 1`. `--no-wait`
bypasses the one-minute load threshold, but still waits for active gates;
prefer instructions to wall time in such runs. To retry one failed size
without changing the neighbors, use `sweeps --point NAME:SIZE`. Set
`--verin-timeout SECONDS` to extend the Verin process deadline independently
of Mathematica’s per-call `--limit SECONDS`. `report --ranked` lists checked,
counted slowdowns by retired instructions with both wall times in milliseconds.

## How it is measured

**What counts.** The CAS work of one call, in retired instructions, on both
sides; wall time is recorded too, but the machine is shared with several build
lanes, so instructions lead. Neither side counts startup, parsing of the input,
package loading, or printing.

- **Verin:** the `sweep` example of `verin-benchmarks` (sizes) and the
  harness's own child mode (workloads): release build, a fresh workspace per
  run, the result cache off, one unmeasured warm-up run, then the measured
  region read with the process's hardware counters (`proc_pid_rusage`), the
  empty-region floor subtracted. Inputs are parsed or built before the region.
  The real-workload comparison requests one Verin worker.
- **Mathematica (Wolfram Engine 15.0, `$ProcessorCount` 8):** the kernel reads
  its own process-wide counters (all threads) through `ForeignFunctionLoad` of
  `proc_pid_rusage` around each call, so kernel startup (about 13 billion
  instructions, varying by a few hundred million from run to run) never enters
  the number. Each measured call runs after `ClearSystemCache[]` and inside
  `TimeConstrained`; the floor (two counter reads around
  `AbsoluteTiming[Null]`) is subtracted. A warm-up call of the same operation
  on the sweep's smallest size runs first, so package autoloading is not
  counted, matching Verin's warm-up. Wall time is `AbsoluteTiming`. Cycles per
  second above about 4 GHz show that Mathematica used more than one core.
- **Pairing:** each size runs as a Verin process, then the same calls in one
  persistent kernel (one kernel per sweep), and again for a second round when
  the size is cheap. The workload comparison pairs passes through the same
  corpus, with one persistent Wolfram kernel. Counts are medians.
- **Validation** (`just bench-mathematica validate`): the floor, linearity
  (two and four back-to-back calls in one region cost two and four times one),
  the whole-process count (`/usr/bin/time -l` on a kernel running the call four
  times, minus an empty kernel, divided by four) against the in-kernel count,
  and the A/A spread (max − min over median of identical repeated calls),
  recorded per item as `spread`.
- **Priority:** `nice -n 10` on both measured processes, `GOVERNOR_EXEMPT=1`
  on the Wolfram kernel only. A shared lock serializes comparisons across
  worktrees. By default the runner waits while a gate is active or the
  one-minute load exceeds 8. Cargo uses two build jobs.

**Same question, faithful translation.** Inputs are generated once as text and
read by both systems (`just/mathematica_inputs.py`), or, for workloads, built
in Wolfram Language using the Rust programs' constant tables where available
(`just/mathematica_workloads.py`). Each operation maps
to the closest built-in: `expand` → `Expand`, `factor` → `Factor`, `gcd` →
`PolynomialGCD`, `groebner_basis` → `GroebnerBasis` with the same
`MonomialOrder` and variable order, `determinant` → `Det`, `inverse` →
`Inverse`, `integrate` → `Integrate`, `solve` → `Solve`, `series_expansion`
→ `Series` (the same inclusive order), `limit` → `Limit`. Semantic
differences are recorded per item: Verin attaches conditions (`det ≠ 0`,
branch-cut guards on antiderivatives) where Mathematica answers the generic
case. The `1/(a + b x²)` comparison explicitly asks `Integrate` for the two
singular coefficient branches as well as the generic primitive and checks
all three derivatives; it does not treat the generic answer as complete.
The generic exact matrix inverse and linear-solve workloads check the
determinant condition, compare the entries at their expected shape, and
verify the original matrix equations.
Structural comparisons without a corresponding
built-in (such as common-subexpression lifting and the polynomial
subresultant sequence) identify their Wolfram Language implementation in
the workload notes. The two data-backed Jacobians require the same local
`VERIN_SYMPY_BENCHMARKS` checkout on both sides; no inputs are copied into
the repository.

The exact dense sweeps also compare solve, rank, null space, eigenvalues,
and characteristic polynomials at increasing sizes. A null-space basis
need not match entry by entry: both answers must have the known dimension,
be independent, and be annihilated by the input. The spectral inputs are
dense rational matrices made by conjugating a diagonal matrix by a rational
Householder reflection. This gives an independent exact spectrum. Verin’s
eigenvalue timing includes forming the characteristic polynomial and finding
all its roots; the characteristic-polynomial timing is reported separately.

**Checked answers.** No answer is timed as a win unless it agrees
(`just/mathematica_checks.py`): polynomials and matrices are evaluated exactly
at the same random rational point on both sides (Verin in its own process),
gcds agree up to a unit, factorizations have the same multiset of (degree,
multiplicity) and the same product, Gröbner bases are equal once made monic,
antiderivatives differentiate back to the integrand on both sides (40 digits
at two points for the original sweeps, or exactly on the stated domain for
the logarithm-power sweep and the workload primitive checks). Series also
compare the order when both programs return it; fractional orders use an
integer coordinate on the positive real germ. Finite solution sets use
exact algebraic equality for every coordinate; the sweep bridge maps the
zero-based Verin root index using Verin's real-first conjugate-pair order
before comparing tuples. Older stored sweeps used numerical matching.
Parameterized solutions compare conditions
including singular cases; the cubic fit comparison keeps the data values
symbolic at 13 exact abscissa pairs. The Gait2D Jacobian compares all 756
entries at three exact real points, not by a global identity proof.
High-precision numerical comparisons check the requested digits and compare
an independently evaluated Wolfram value with the exact Verin enclosure
endpoints. Limits are checked against the same exact values.

**Verdicts** are "Verin N× faster" or "N× slower" by instructions.
Failed checks and timeouts have no verdict. Very small measurements can be
sensitive to the size and variability of the floor; they should not drive
priorities. The report also gives totals over checked heavy workload rows.

## Workload coverage

The 219 workload IDs that originally had no translation cover 180 distinct
programs. Each program now has a checked pair in the results store: one warm-up
and three measured calls per engine, with medians and ranges relative to the
median. Workload IDs that share a program share the measurements. All 527 IDs
now have translations; 518 have checked pairs, and the nine previously unchecked
rows retain their earlier status. The local fixture checkout is needed to rerun
the data-backed workloads, not to read the results.

Among the new pairs, the 30,000-digit real cube root is a clear performance gap:
86.4 ms versus 2.13 ms, with 37.7 times Mathematica’s retired instructions.
Complex power, logarithm and arcsine at the same precision also take more
instructions in Verin. The very short arithmetic calls in the ranking should
not be interpreted as comparable optimization priorities.

### Concurrent comparisons

The machine lock is released between paired rounds of a sweep point,
workload, or simplification, so another comparison can run without
waiting for the full sweep. Both engines in a pair still run alone.
Loading the current results, merging completed rows, and atomically
replacing the JSON use a separate short-lived lock. Different sweep sizes
and workload IDs coexist; a repeat replaces only its own row. Concurrent
simplification comparisons can share an output when their measurement
settings agree; otherwise, use distinct `--output` paths.

## Size scaling and the one-second comparison

Start with the stored results, without starting either engine:

```sh
just bench-mathematica scaling-report
```

The scaling report fits log cost against log size on the three largest
checked paired points for each metric. A steeper Verin slope is flagged
even when Verin is currently ahead. The crossing is where the fitted
lines meet; future crossovers rank by distance from the largest fitted
size, not by absolute size across unrelated workload families. A fit over
three points is a local signal, not a claim about asymptotic complexity.
An item number (such as the Gruntz suite index) is not a size.

The [five-second algebra and simplification ranking](../measurements/2026-12-22-algebra-gap-ranking.md)
excludes domain-changing, failed and censored comparisons. The [latest
checked panel](../measurements/2026-12-22-algebra-gap-ranking.md#after-centered-short-division)
puts univariate GCD closest to parity, but the former wall losses at
19,200 and 40,000 did not persist after the changes. At 15,200 the
paired wall ratio was 1.03, within the observed run-to-run spread.

The table is ordered by the ratio of wall medians at each family's
largest shared checked size. Slopes are local log–log fits on the stated
matched sizes, not asymptotic estimates. The linked panel identifies
which earlier fit is retained if the latest retries did not check enough
shared sizes.

| Family | Largest matched size | Wall ratio, V/M | Fit sizes | Wall slopes, V / M | Instruction slopes, V / M |
|---|---:|---:|---|---:|---:|
| Univariate GCD | 48,000 | 0.721 | 15,200, 19,200, 40,000, 48,000 | 0.86 / 1.16 | 0.92 / 1.11 |
| Dense univariate factor | 900 | 0.116 | 480, 720, 900 | 1.25 / 1.55 | 2.05 / 2.33 |
| Swinnerton–Dyer factor | 7 | 0.083 | 5, 6, 7 (pre-change, fit on $2^k$) | 1.80 / 3.35 | 1.71 / 3.10 |
| Multivariate factor | 33 | 0.066 | 25, 29, 33 | 3.11 / 2.97 | 2.91 / 4.70 |
| Multivariate GCD | 36 | 0.062 | 30, 33, 36 | 3.79 / 5.04 | 3.45 / 4.33 |
| Partial fractions | 1,296 | 0.0085 | 972, 1,152, 1,296 (earlier panel) | 1.78 / 0.66 | 1.75 / 2.00 |
| Integration by partial fractions | 32 | 0.0012 | 8, 16, 32 | 0.78 / 2.03 | 1.12 / 3.32 |
| Surd-square simplification | 6 | 0.00015 | 4, 5, 6 | 2.27 / 4.67 | 2.25 / 4.93 |

### Wider checked algebra frontier

The [extended panel](../measurements/2026-12-22-extended-algebra-frontier.md)
starts from the following exact pairs. It compares the largest size
with at least two checked pairs per family; a timeout or unfinished
check does not count as a loss.

| Family | Checked size | Pairs | Verin median | Mathematica median | Wall ratio, V/M |
|---|---:|---:|---:|---:|---:|
| Integer discriminant | 256 | 3 | 1.255 s | 0.111 s | 11.34 |
| Polynomial-entry linear solve | 24 | 3 | 1.595 s | 0.187 s | 8.51 |
| Integer resultant | 256 | 3 | 0.434 s | 0.076 s | 5.71 |
| Rational definite sum | 512 | 3 | 6.11 ms | 2.83 ms | 2.16 |
| Five-variable GCD (consecutive cofactors) | 7 | 2 | 1.815 s | 1.094 s | 1.66 |
| Five-variable GCD (independent cofactors) | 7 | 3 | 1.764 s | 1.164 s | 1.51 |
| Polynomial-coefficient resultant | 32 | 3 | 1.056 s | 0.752 s | 1.40 |
| Polynomial-coefficient discriminant | 24 | 2 | 0.317 s | 0.264 s | 1.20 |
| Four-variable GCD | 10 | 2 | 1.393 s | 2.119 s | 0.66 |
| Laurent quotient series | 384 | 3 | 2.194 s | 3.582 s | 0.61 |
| Katsura Gröbner basis (graded reverse lexicographic) | 5 | 3 | 25.1 ms | 89.7 ms | 0.28 |
| Katsura Gröbner basis (lexicographic) | 5 | 3 | 24.1 ms | 195.4 ms | 0.12 |
| Cyclic Gröbner basis | 6 | 3 | 79.2 ms | 701.6 ms | 0.11 |
| Taylor quotient series | 1,920 | 3 | 328.8 ms | 4.221 s | 0.078 |

The first change replaced fraction-free elimination for dense integer
eliminants with word-prime images and a bounded, exact CRT lift. The
integer discriminant now leads at degree 512 (0.609 s vs 0.711 s,
two exact pairs); the integer resultant leads at degree 256 (0.0336 s
vs 0.0884 s, three pairs). The checked degree-256 discriminant fell
from 1.255 s to 0.0437 s. Interpolation extends the same improvement
to polynomial coefficients: the discriminant leads at degree 40
(0.0354 s vs 2.195 s, two pairs) and the resultant at degree 48
(0.0678 s vs 3.633 s, three pairs). Larger censored calls do not move
the frontier.

The polynomial-entry solve also now leads. Modular evaluation of the
augmented matrix gives the Cramer numerators and determinant together.
The 24-row Verin median fell from 1.595 s to 0.0217 s (Mathematica:
0.232 s), and the checked frontier moved to 32 rows (0.0468 s vs 0.860 s,
three pairs). Exact checks include both the full solution and determinant
guard. Balanced exact accumulation closed the rational sum's old
512-term loss (0.886 ms vs 2.863 ms). Dense mixed-radix trial division
also closed the two five-variable GCD wall losses without requiring
cofactors to differ by a constant.

**After the changes**, the ranked checked frontiers are:

| Family | Checked size | Pairs | Wall ratio, V/M |
|---|---:|---:|---:|
| Rational definite sum | 4,096 | 8 | 1.005 |
| Integer discriminant | 512 | 2 | 0.856 |
| Laurent quotient series | 384 | 3 | 0.643 |
| Five-variable GCD (independent cofactors) | 7 | 2 | 0.620 |
| Integer resultant | 256 | 3 | 0.380 |
| Katsura Gröbner basis (graded reverse lexicographic) | 5 | 3 | 0.280 |
| Polynomial definite sum (distinct inputs) | 32 | 7 | 0.126 |
| Katsura Gröbner basis (lexicographic) | 5 | 3 | 0.123 |
| Cyclic Gröbner basis | 6 | 3 | 0.113 |
| Taylor quotient series | 1,920 | 3 | 0.078 |
| Polynomial-entry linear solve | 32 | 3 | 0.054 |
| Five-variable GCD (consecutive cofactors) | 8 | 3 | 0.042 |
| Four-variable GCD | 11 | 3 | 0.026 |
| Polynomial-coefficient resultant | 48 | 3 | 0.019 |
| Polynomial-coefficient discriminant | 40 | 2 | 0.016 |

The rational sum is within wall-time noise at 4,096 terms (pooled
32.69 ms vs 32.53 ms), but still loses on instructions (125.7M vs
97.5M). Profiling points to shared large-integer rational reduction.
Further work needs a choice
between improving the portable arithmetic and extending the optional
native backend with the same resource limits. Independent five-variable
GCD still retires more instructions despite its wall lead. Its next
rung is censored; further work needs a reconstruction and verification
strategy for dense cofactor support.

The separate degree-32 polynomial sum controls, with seven distinct
sums rather than repeated evaluations, have a ratio of 0.126 (2.18 ms
versus 17.28 ms). Algebraic-extension factoring is unranked: Verin has
no coefficient-field argument, so its rational factorization is not an
answer over the requested extension. Matching the reference requires
an explicit number-field API, including field selection and factor
normalization.

The remaining positive wall-slope differences in the earlier panel are partial fractions
(+1.12) and multivariate factor (+0.14). Neither has a higher
instruction slope or a measured wall loss at its checked frontier.
The largest partial-fraction retry checked a large elapsed lead but
could not replace the noisy three-size wall fit.

To rerun the wider panel, use `just bench-mathematica sweeps` with a
local `--store`, `--limit 5 --stop 5`, and `--only FAMILY` for the desired
ladders. Use `--point FAMILY:SIZE --verin-timeout 5` to retry a single
registered rung with one timed call per engine. The published medians
use independent, exact-checked pairs; do not include censored trials.

For the separate scaling pass, copy the existing results to a working
store and run the following. `--only NAME` can restrict the families;
`--prebuilt` uses a release sweep example already built from this revision.

```sh
cp benchmarks/mathematica/sweeps.json target/scaling.json
just bench-mathematica scaling-pass --store target/scaling.json
just bench-mathematica scaling-report --store target/scaling.json
```

The pass prefers stored observations in 0.75–1.5 s and probes missing
sizes on bounded ladders. It shortens a step when a local fit predicts
the one-second point, interpolates between times on either side of the
band, and searches below a timed-out upper size. If the band cannot be
reached, the report marks the closest observed point as off target.

New measurements use one sample and a 10-second deadline per engine
invocation. A Verin timeout is a censored process observation: parsing
and rendering also count against its deadline, but are not included in
its reported operation time. The pass reuses stored Mathematica timings
even if it needs a fresh, unmeasured answer to check Verin. If there are
fewer than three checked sizes for a fit, it can pair further stored
Mathematica sizes. Historical times beyond 10 seconds are not fit points.

Queue waits, input generation outside the sample lock, and builds do not
count against the one-hour budget. Time under the sample lock, including
kernel startup and checking, counts. The pass saves its observations and
status incrementally. To continue on the original budget, use `--resume`
with the same store. `--executable PATH --revision COMMIT` pins a separate
release executable. Note revision differences when interpreting fits
assembled from stored observations.

For precision rather than input-size scaling, see the [fixed-precision
comparison](../measurements/2026-12-20-numeric-precision-scaling.md). It
uses the same cap, anchor and fits, but only uses the four prescribed
decimal precisions and does not interpolate to extra rungs. The [high-precision
matrix pass](../measurements/2026-12-21-numeric-matrix-scaling.md) instead
fixes the decimal precision and interpolates matrix dimensions for the
determinant, solve, and eigenvalue workloads.

## Fixed real simplification workloads

`benchmarks/mathematica/real-simplify.json` registers captured scalar calls,
not size lifts. The fixed panel takes pairs with stored Mathematica times
of at least 90 ms, plus the ten highest stored Verin/Mathematica ratios
per family, coalescing duplicate arguments with the same symbol domains
and strategy. Tags are not exclusive: a rational quotient of exponentials
belongs to both groups. A row times the general simplifier on the captured
argument; `source_operation` identifies the original suite call, not the
benchmarked algorithm. Use one local output for the baseline and candidate:

```sh
just bench-mathematica real-simplify --output target/real-simplify.json \
    --executable target/sweep-before --revision BASELINE_COMMIT
just bench-mathematica real-simplify --output target/real-simplify.json \
    --executable target/sweep-after --revision CANDIDATE_COMMIT --mathematica-from BASELINE_COMMIT
just bench-mathematica real-simplify-report target/real-simplify.json
```

Each pairing uses the same symbol domains on both engines. The capture may
have more specific assumptions than Verin's standard domains can express;
those facts are not silently supplied to only one engine. `passes` pairs
with `Simplify`; `search` pairs with `FullSimplify` with a 9.8 s search
budget. Repeated timings exclude parsing and warming. The domain audit
checks both results against the held source, including original subexpression
poles. The same-domain ranking requires equality to the source on the same
domain. Identical unguarded answers alone are not enough: both may fill the
same hole in the source. The report separates rows with no sampled difference
from those with a witnessed domain change or insufficient evidence. A time at the budget cap is a
censored observation, not a completed time for ratio ranking.

The one-hour cap counts locked wall time across both revisions and retries
in the **same** output. Queueing behind a gate or other measurements and
building pinned executables are outside that budget. Interrupted runs can
resume using the same output and revision; `--retry-errors` retries transport
failures, `--refresh-audit` checks saved answers without repeating their
timings, and `--script-kernel` uses a fresh local Wolfram kernel per call.

## Exact matrix operations (2026-12-22)

Each pair uses identical integer or rational entries and asks for an exact
answer. The sweep generates dense integer matrices for determinant and
inverse, dense rectangular-rank profiles in square arrays for rank and null
space, and dense rational symmetric matrices for the spectrum and four
factorizations. The factorization family is positive definite with simple
spectrum; it does not represent the nonsymmetric or general algebraic case.
The generating eigenvalues are used by the checker, not given to either timed
operation. The null-space checker compares dimensions, independence and
annihilation, not the choice of basis. The decomposition checker separately
checks exact entries, factor shape, orthogonality and the defining equations
for both engines.

Mathematica 15.0.0's built-in `HessenbergDecomposition` and
`SchurDecomposition` returned approximate factors for these inputs. Their
native times are not exact speed comparisons. The exact counterparts in the
sweep use a rational Krylov orthogonalization for Hessenberg and normalized
`Eigensystem` vectors for symmetric Schur. The exact SVD uses
`SingularValueDecomposition`; the exact polar reference builds the two polar
factors from that SVD. That polar reference is general for the full-rank
square inputs; the Verin optimization additionally exploits certified
positive definiteness.

```sh
just bench-mathematica sweeps --sizes 3 --limit 5 --stop 5 \
  --only matrix_determinant_exact --only matrix_inverse_exact \
  --only matrix_rank_exact --only matrix_null_space_exact \
  --only matrix_spectrum_exact --only matrix_decomposition_ \
  --store target/exact-matrix-sweeps.json
```

The measurements cap each operation, warm-up and exact check at five seconds;
startup, parsing and result rendering are not timed as operations. Local
Wolfram startup is outside the per-call cap. The sweep supports
`--script-kernel` if a persistent kernel is unavailable, and
`--executable PATH --revision COMMIT` for repeating a fixed Verin release build.

Report medians from three samples per point. The instruction counts exclude
Verin's measured empty-call floor. Wall times are supporting observations:
with separate batches they are more sensitive to contention than instruction
counts. A stored Wolfram reference and its exact check can be reused only
when the input and the complete serialized Verin answer are unchanged.

All 27 points passed the exact checks. The baseline Verin build was
`082ee1e5` and the optimized build was `a8da8cd7`. The latter produced
byte-identical complete answers on all 27 inputs, so the exact Wolfram
reference samples and verdicts are shared between builds.

| Operation | Size | Verin before (M instr.) | Verin after (M instr.) | Mathematica (M instr.) | Verin / Mathematica (ms) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Determinant | 16 | 1.947 | 1.942 | 3.896 | 0.262 / 0.602 |
| Determinant | 32 | 2.773 | 2.625 | 5.297 | 0.993 / 1.540 |
| Determinant | 64 | 23.394 | 22.941 | 35.793 | 5.258 / 5.599 |
| Inverse | 16 | 4.663 | 4.638 | 8.385 | 2.212 / 1.870 |
| Inverse | 32 | 22.932 | 22.999 | 67.682 | 5.826 / 14.404 |
| Inverse | 64 | 174.973 | 174.114 | 681.212 | 29.867 / 112.200 |
| Rank | 16 | 0.330 | 0.328 | 3.289 | 0.077 / 1.151 |
| Rank | 32 | 1.003 | 0.995 | 21.142 | 0.445 / 5.174 |
| Rank | 64 | 5.181 | 5.193 | 97.948 | 1.160 / 29.563 |
| Null space | 16 | 1.615 | 1.387 | 3.571 | 0.276 / 1.226 |
| Null space | 32 | 7.883 | 6.965 | 20.638 | 2.796 / 5.468 |
| Null space | 64 | 56.425 | 52.382 | 100.711 | 13.936 / 16.213 |
| Eigenvalues | 8 | 1.632 | 1.628 | 13.435 | 0.699 / 4.323 |
| Eigenvalues | 12 | 2.791 | 2.827 | 38.826 | 1.252 / 12.700 |
| Eigenvalues | 16 | 5.311 | 5.289 | 108.461 | 1.912 / 28.460 |
| Hessenberg | 4 | 0.885 | 0.824 | 4.826 | 0.158 / 2.528 |
| Hessenberg | 8 | 15.611 | 13.304 | 144.629 | 5.002 / 52.140 |
| Hessenberg | 12 | 101.018 | 86.984 | 1299.675 | 30.708 / 433.028 |
| Schur | 4 | 3.621 | 1.102 | 3.473 | 0.232 / 1.852 |
| Schur | 8 | 30.046 | 3.251 | 21.628 | 0.638 / 8.646 |
| Schur | 12 | 106.832 | 6.969 | 73.489 | 1.291 / 23.900 |
| SVD | 4 | 2.548 | 1.181 | 5.138 | 0.214 / 1.870 |
| SVD | 8 | 18.703 | 3.706 | 27.395 | 0.716 / 9.547 |
| SVD | 12 | 78.602 | 8.709 | 83.595 | 3.462 / 24.981 |
| Polar | 4 | 3.752 | 0.106 | 6.274 | 0.022 / 1.950 |
| Polar | 8 | 28.215 | 0.508 | 29.546 | 0.098 / 10.655 |
| Polar | 12 | 110.386 | 1.773 | 88.845 | 0.863 / 28.265 |

At the largest matched size, the initial gaps were Schur first, then polar
and SVD. Schur now uses mutually orthogonal symmetric eigenspaces directly
instead of orthogonalizing a generalized eigenvector flag. SVD avoids
forming the Gram matrix when an exact LDL factorization certifies positive
definiteness. In that case the polar factors need no spectral computation at
all. A word-size kernel image proposes simple rational eigenvectors for Schur
and SVD; its reconstructed vectors are checked exactly before use. The
symmetric Hessenberg path uses the three-term orthogonal recurrence. Early
exit from a failed triangular test reduces the dense determinant's scanning
cost, and large null-space computations reuse the modular reduction's rank
information instead of running a preliminary rank-only elimination.

The inverse's 16-row wall comparison flipped on a repeat of the same build
(0.826 ms Verin vs the stored 1.870 ms Wolfram median), despite similar
instruction counts. The slower first wall median is retained above; it was
not a reproducible slowdown. Every matched point is below Mathematica in
measured instructions. This does not establish asymptotic crossover points
or parity with approximate Hessenberg and Schur routines.
