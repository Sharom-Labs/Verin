# Katsura solving and exact basis follow-up

This pass starts from the [wide sparse expansion hand-in](2026-12-21-wide-sparse-expansion.md).
It uses stored, checked Wolfram Engine 15.0.0 timings from the
[previous comparison](2026-12-21-symbolic-scaling-follow-up.md), not new
Mathematica runs. Each Verin pair uses release builds, one worker and a
cold result cache. The sides alternate order. Neither answer printing
nor checking is timed; instruction counts subtract the read floor.

## Changes

- **Solving.** Sampling Katsura size 4 showed the cost of normalizing
  high powers of explicit algebraic roots after substitution. For a
  wide triangular coordinate, find a short exact rational relation for
  the projection value once. Horner evaluation modulo that relation
  reduces the coordinate before building its value. A missing bounded
  relation falls back to ordinary substitution. Small coordinates and
  coordinates subject to membership checks retain the existing rules.
- **Lexicographic basis.** The wide shape-position profile showed time
  in exact elimination and coefficient GCDs. In an augmented row, the
  GCD of two disjoint sums is a multiple of the row content. Accept it
  only if it divides every entry exactly, and fall back to ordinary
  content removal if the bounded checks do not settle it. The shape
  solver's singular-case fallback is unchanged.
- **Graded basis.** Sampling cyclic 6 showed substantial time finding
  the content of reduced rows. Katsura 8 also spent time merging
  shifted terms and updating coefficients. On wide integral rows the
  content calculation can start with two shorter tail coefficients,
  rather than taking a GCD of the two wide leading coefficients. The
  remaining entries still determine the exact content. More frequent
  normalization, changing divisor order, and inlining monomial
  comparison did not earn a change on the measured rows.

## Paired measurements

Three alternating cold pairs at normal priority. The control is the
sparse expansion hand-in (`3647e0e4`); the candidate includes the solve
and basis changes (`921b69a3`).

| Case | Wall seconds, control → candidate | Instructions (millions), control → candidate | Stored Mathematica seconds / instructions (millions) |
|---|---:|---:|---:|
| Katsura solve 2 | 0.0005215 → 0.0005248 | 3.018 → 3.01 | — |
| Katsura solve 3 | 0.001371 → 0.001274 | 12.79 → 12.5 | — |
| Katsura solve 4 | 0.01918 → 0.02105 | 244.1 → 210 | 0.0774 / 454 |
| Projection and lift 3 | 0.000196 → 0.0001856 | 1.127 → 1.128 | — |
| Projection and lift 210 | 0.01006 → 0.0101 | 131.7 → 131.7 | 1.154 / 5,433 |
| Quadratic fibres 5 | 0.000207 → 0.0002123 | 1.421 → 1.417 | — |
| Quadratic fibres 210 | 0.02992 → 0.02979 | 443.7 → 443.7 | 1.549 / 5,714 |
| Cyclic 5, graded | 0.001333 → 0.0013 | 16.29 → 16.19 | — |
| Cyclic 6, graded | 0.1139 → 0.1113 | 1,635 → 1,628 | 0.139 / 2,224 |
| Cyclic 5, lex | 0.002256 → 0.002224 | 28.66 → 28.59 | 0.109 / 381 |
| Cyclic 6, lex | 0.3107 → 0.2827 | 3,919 → 3,924 | 1.704 / 7,444 |
| Katsura 4, lex | 0.0013 → 0.001269 | 15.02 → 15 | — |
| Katsura 5, lex | 0.02157 → 0.02077 | 287.4 → 278 | — |
| Katsura 6, lex | 1.088 → 0.8002 | 11,571 → 10,118 | 3.509 / 14,708 |
| Katsura 7, graded | 0.602 → 0.5855 | 8,714 → 8,714 | — |
| Katsura 8, graded | 6.327 → 7.188 | 89,858 → 88,206 | 20.76 / 203,623 |

Two separate cold pairs at background priority, as in the earlier
scaling pass:

| Case | Wall seconds, control → candidate | Instructions (millions), control → candidate | Stored Mathematica seconds / instructions (millions) |
|---|---:|---:|---:|
| Katsura solve 4 | 0.07975 → 0.05651 | 244.1 → 209.4 | 0.0774 / 454 |
| Cyclic 6, graded | 0.9692 → 0.6375 | 1,640 → 1,636 | 0.139 / 2,224 |
| Katsura 6, lex | 3.641 → 3.39 | 11,599 → 10,144 | 3.509 / 14,708 |
| Katsura 8, graded | 33.73 → 30.1 | 90,006 → 88,339 | 20.76 / 203,623 |

Katsura solve used 14% fewer instructions and its background median
fell below the stored clock, though one candidate sample took 81.2 ms.
Katsura lex used 12.6% fewer instructions and both background candidate
samples beat the 3.509 s reference. The older 1.098 s reference still
lies between the normal and background runs. Katsura graded size 8
saved about 1.8% of the work; cyclic graded was essentially unchanged
in instructions. Both graded cases remain above their stored wall
clocks at background priority, despite beating them in the
normal-priority repeats.

The separate raw-polynomial probes also returned identical entire bases.
The lex size-6 probe moved from 11.56 to 10.11 B instructions, and the
graded size-8 probe from 89.68 to 88.00 B. Cyclic graded was essentially
unchanged in the probe. Normal-priority clocks and background clocks
are reported separately; a win over a stored clock is not a simultaneous
wall comparison, and fewer retired instructions do not establish a faster
wall time at a different priority.

### Small inputs

The warm control rerun used five alternating pairs, with 15 measured
calls per side after warm-up (result cache disabled). The largest
instruction increase was under 1%, on the 26 µs projection case.

| Small control | Wall microseconds, control → candidate | Instructions (millions), control → candidate |
|---|---:|---:|
| Katsura solve 2 | 142.0 → 141.3 | 1.921 → 1.921 |
| Katsura solve 3 | 675.8 → 658.2 | 8.861 → 8.747 |
| Projection and lift 3 | 25.7 → 26.2 | 0.351 → 0.355 |
| Quadratic fibres 5 | 58.4 → 56.4 | 0.784 → 0.782 |
| Cyclic 5, graded | 1,146.8 → 1,116.8 | 15.321 → 15.344 |
| Cyclic 5, lex | 2,064.0 → 2,016.4 | 27.154 → 27.172 |
| Katsura 4, lex | 1,072.1 → 1,070.0 | 13.896 → 13.863 |

## Verification

All paired runs returned identical complete output across the builds.
For Katsura solve size 4, a separate rational-arithmetic check substituted
all 16 returned tuples into the original equations: four explicitly in
`Q(sqrt(2))` and twelve by reducing in `Q[t]/(h)` for the indexed roots'
reported degree-12 defining polynomial `h`. The exact lex regression
independently computes graded bases of the original ideal over two primes
and checks both directions of ideal containment against the returned lex
basis.

The five regular instruction pairs covered 187 checking, 135 polynomial,
and 74 solving tests. Median changes across the tests were −0.06%,
+0.004%, and +0.08%, respectively. The two largest apparent increases
in individual tests did not reproduce in nine isolated pairs. A small
triangular solve in the isolated pairs moved from 1.968 to 1.969 M
instructions; the indexed-root shape control moved from 4.978 to 5.016 M.

All 43 slow polynomial tests and eight slow Gröbner solving tests passed,
as did scoped all-target Clippy, 59 C tests plus the compiled C example,
and 125 Python solving, algebra, and reachability tests on a fresh
editable build.
