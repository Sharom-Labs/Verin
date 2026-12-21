# Exact graded certificates and lexicographic conversion

The [certified modular matrix route](2026-12-21-certified-graded-matrices.md)
left Katsura 8 above the stored Mathematica wall clock at background
priority. A separately instrumented release build measured the following
phases for Katsura 8 at normal priority. Exact echelon is included in the
whole certificate; symbolic time includes the certificate's column plans.
The remaining time includes modular interreduction and dehomogenization.

| Phase | Seconds |
| --- | ---: |
| Symbolic preprocessing | 0.046 |
| Modular echelon | 0.259 |
| Chinese remaindering and rational reconstruction | 0.291 |
| Exact fraction-free echelon | 3.296 |
| Whole certificate | 3.323 |
| Whole operation | 4.086 |

About 81% of the operation was inside the exact certificate. Closing the
symbolic graph first and dropping columns from which no unreducible
column is reachable preserved the full bases, but did not change the
Katsura 8 instruction count materially. Pruning alone does not address
the expensive arithmetic in this case.

## Order conversion

For lex problems that already schedule a graded-first computation, use
the certified modular route when it accepts the input. Its output, not
a modular image, supplies the quotient staircase and exact normal forms
for bounded FGLM. FGLM constructs relations by exact linear dependencies
in that quotient. Its independent standard monomials exhaust the known
quotient dimension, so the lex relations generate the source ideal. The shape case constructs the same proof from an
exact invertible Krylov system. Where the quotient is not finite and
small enough for FGLM, the existing lex completion remains unchanged.
The Gröbner solver consumes the same public lex basis; its solution
lifting and domain checks do not change. A dense system with only one
quadratic leading monomial stays on the sparse route: the first
cancellations are cheap even if the input rows look large.

## Adaptive exact row normalization

The exact echelon checker can divide a working row by its nonzero
integer content whenever convenient. This rescales the row and its
remainder by a nonzero rational, leaving the exact zero test unchanged. The previous fixed interval paid
for a gcd and a pass of exact divisions even when the working row was
already small. Now the interval is bounded on both sides, and a growing
pivot triggers an earlier normalization. Cancellation and interrupt
checks are unchanged. The change applies to the certificate, not to
how the modular rows are chosen or how a candidate is reconstructed.

On the matched phase probe, the Katsura 8 certificate fell from 3.323 s
to 2.750 s; symbolic preprocessing was 0.048 s and modular echelon
0.258 s. The exact certificate still dominates. The same probe retained
the full cyclic 6/7 and Katsura 8/9 bases. Alternate reducer orderings,
column pruning, postponing untouched scales, and checking in the
transpose did not give a comparable instruction reduction on Katsura 8.

## Paired release calls

The control is `d1ec0742` and the candidate is `af56b1bf`. Each pair
measured the same polynomial operation with prebuilt inputs, alternating
sides in successive trials. Construction, comparison, and serialization
were outside the clock, and the instruction counts subtract the counter
read floor. Every call returned the same full primitive integer basis.

| Priority and case | Wall seconds, control → candidate | Retired instructions (millions), control → candidate |
| --- | ---: | ---: |
| Background, Katsura 8 graded | 22.850 → 20.224 | 66,582 → 56,973 |
| Normal, Katsura 8 graded | 4.156 → 3.427 | 66,465 → 56,856 |
| Normal, Katsura 9 graded | 44.895 → 37.581 | 653,671 → 539,535 |
| Normal, cyclic 6 graded | 0.01967 → 0.01929 | 282.7 → 281.2 |
| Normal, cyclic 6 lex | 0.3549 → 0.2093 | 3,894 → 2,597 |
| Normal, Katsura 5 lex | 0.02104 → 0.02004 | 277.0 → 277.0 |
| Normal, Katsura 6 lex | 0.8254 → 0.8265 | 10,156 → 10,092 |

The table gives medians of five pairs, except for three pairs on normal
Katsura 8 and two on Katsura 9. All five background candidate samples beat the stored
Mathematica 15.0.0 clock of 20.760 s (203,623 M instructions). Each
Katsura 8 basis contained all 143 polynomials. Four candidate runs took
19.103–20.435 s and one took 13.497 s. This is a historical clock comparison;
one paired control sample beat its candidate, but retired instructions
fell about 14.4% in all five pairs. Normal-priority timings tell the same
instruction story without the background scheduling variation.

Cyclic 6 lex is positive-dimensional: the quotient check declines FGLM,
and the existing exact lex completion takes the certified graded basis
as its starting generators. Its median instruction count fell by 33%.
Katsura 5 and 6 have finite quotients and use exact FGLM. Their conversion
cost accounts for most of the lex call, leaving little effect on the
whole operation from the cheaper graded computation.

## Final small controls and solving

After adding the single-lead scheduling guard (`de728379`), five
alternating pairs repeated the small public basis operations in warmed
sessions (15 measurements per side and pair, three for cyclic 6 lex).
The table gives the median measured call across those pairs. The solver
points measured five alternating pairs of explicit `method="groebner"`
calls. Full bases or complete solution sets, as applicable, matched the
control in every case.

| Case | Wall milliseconds, control → candidate | Retired instructions (millions), control → candidate |
| --- | ---: | ---: |
| Cyclic 4 graded | 0.0409 → 0.0413 | 0.585 → 0.578 |
| Cyclic 5 graded | 1.135 → 1.105 | 15.34 → 15.29 |
| Katsura 4 lex | 1.018 → 1.016 | 13.50 → 13.47 |
| Katsura 5 lex | 18.798 → 17.606 | 245.4 → 240.0 |
| Cyclic 6 lex | 274.458 → 191.870 | 3,738 → 2,519 |
| Dense shape system, 4 variables, solve | 0.211 → 0.203 | 1.284 → 1.307 |
| Dense shape system, 6 variables, solve | 0.233 → 0.232 | 1.831 → 1.829 |
| Katsura 5 solve | 3,658 → 3,672 | 46,254 → 44,809 |

The smallest graded case varied by several microseconds across batches;
its 0.4 µs difference is within that spread and it used fewer
instructions. The six-variable shape control initially regressed from
about 1.85 M to 2.45 M instructions because its equations all had the
same quadratic lead. With the guard, its instruction count and wall time
are back at the control. Katsura solving reduced total instructions by
3.1%, while end-to-end wall time was effectively unchanged. The cyclic 6
speedup is a basis result, not a solver result: the control did not
finish a complete cyclic 6 solve within 120 s.

## Verification

The scoped checks passed: 396 paired regular Rust tests, 43 slow
polynomial tests, 14 Gröbner solving tests (including the new complete
solution-set regression), 132 algebra tests, and all-target polynomial
Clippy. The C suite passed 59 tests and the compiled end-to-end example.
The rebuilt Python extension passed 125 scoped tests. The direct
polynomial probes compared every exponent and coefficient, including all
143 Katsura 8, 272 Katsura 9, and 17 cyclic 6 lex basis polynomials.
