# Guarded half-angle cancellation and dense factoring

## Simplification

The real-workload fixture `44ba894f` mixes sine and cosine at an angle
with a rational expression in the tangent of its half-angle. The base
release leaves a nonconstant residual in both passes and search.
Mathematica 15.0.0 returns bare zero; the source is undefined at `x = pi`.
Both strategies now return zero subject to the original nonzero tests.
Those tests include the original inverted expressions and the cosine of
the tangent's argument. This is a simplification on the source domain,
not agreement with Mathematica on its extended domain.

The rational preflight can attempt an exact zero before rewriting the
children. The checker lowers sine and cosine shifted by multiples of
π/6 into the same exponential lattice as tangent. It uses only exact
integer and rational coefficients and the principal square root of 3.
The checker reconstructs the proposed guards independently, then checks
that the numerator vanishes. A candidate cannot use cancellation to
remove a source pole.

## Factoring

The short word-size Hensel lift has a fixed divisor throughout each
pair of lifted factors. For wide corrections and several lift digits,
one reversed reciprocal per divisor replaces repeated long division by
two packed products. The reciprocal is computed by exact doubling modulo
the lift prime, and the old small correction path remains available.

When the common linear-coordinate proof has reduced a multivariate
problem to one variable, wide lexicographic factors can be expanded in
output order. The expansion shares the multiplier for each exponent
prefix, using a table indexed by total prefix degree for the suffix.
No sort is needed. Other term orders retain the original expansion.
Neither change alters factor evidence or multiplicity.

## Measurement and validation

Release control `854b550b`. The native runs alternate binary order, use a
fresh process per repetition, and disable the disk cache. A five-second
process watchdog includes parsing and serialization; the reported wall
time is for the operation alone. Simplification also has its own 4.5 s
budget. The Mathematica figures are stored completed observations from
the [wave panel](2026-12-21-wave-simplification.md) and the
[previous factoring calibration](2026-12-21-factor-scaling-follow-up.md).
A fresh reference kernel was suspended during startup; there are no new
Mathematica measurements in this comparison.

The workloads are the two strategies for `44ba894f` in the
[real simplification fixture](../../benchmarks/mathematica/real-simplify.json)
and sizes 480, 720 and 900 from `factor_univariate`, and 21, 25 and 29 from
`factor_multivariate`, in `just/mathematica_sweeps.py`. Use the release
`sweep` example with `repeats=1`, `warm_up=false`, `VERIN_CACHE=off`, and
alternating candidate and control calls. The multivariate requests expand
inputs before timing so both systems factor polynomials, not products
that are already split syntactically.

Five interleaved pairs per row. All 80 native calls completed; no native
operation took more than 143 ms. All 60 factoring outputs passed an
independent coefficient-by-coefficient reconstruction and matched the
reference factor degree lists, with multiplicities. The checked
simplification test independently confirms the candidate result and
rejects the unguarded zero.

| Workload | Base (ms) | Candidate (ms) | Mathematica (ms) | Base → candidate instructions (millions) |
|---|---:|---:|---:|---:|
| Half-angle, passes | 0.746 | 0.294 | 178.379 | 5.534 → 2.975 |
| Half-angle, search | 4.506 | 0.275 | 187.349 | 45.923 → 2.975 |
| Dense univariate, 480 | 35.89 | 40.04 | 253 | 474.8 → 472.9 |
| Dense univariate, 720 | 79.66 | 72.96 | 463 | 1,042.1 → 1,005.0 |
| Dense univariate, 900 | 122.82 | 131.38 | 986 | 1,781.6 → 1,757.3 |
| Dense multivariate, 21 | 5.87 | 6.34 | 377.31 | 66.50 → 65.27 |
| Dense multivariate, 25 | 12.93 | 11.42 | 306.41 | 117.94 → 112.99 |
| Dense multivariate, 29 | 19.11 | 18.96 | 1,269.83 | 193.76 → 187.07 |

Factoring used fewer instructions at every measured size. The changes
are modest: wall time did not improve at every rung, and the base was
already faster than the stored reference at these sizes. The local
three-point log-log instruction slopes are 2.08 → 2.06 for univariate
(Mathematica: 2.34) and 3.31 → 3.26 for multivariate (Mathematica: 3.73).
The corresponding wall slopes are 1.96 → 1.84 (2.08) and 3.68 → 3.39
(3.62). These short fits describe the measured sizes, not asymptotic
complexity.
