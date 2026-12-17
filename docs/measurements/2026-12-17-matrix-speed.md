# Matrix speed (2026-12-17)

Cedar's linear algebra on SymPy's matrix benchmarks (`slow_benchmarks/matrices.py`,
44 workloads in `benchmarks/workloads/sympy-benchmarks-linear-algebra.json`) was
up to 34 times slower than symrs: symbolic and complex matrices ran on
expressions, building and canonicalizing an expression at every Berkowitz step
and calling `cancel` at every Gauss-Jordan step. Branch `matrix-speed` reads such
matrices once into an entry domain and computes there. Every workload is now
below symrs (largest 0.65x, geometric mean 0.088x) and 7 to 67 times faster
than before.

## What changed

- **Entry domain** (`crates/linear-algebra/src/domain/`): entries that are
  polynomials in their symbols with Gaussian rational coefficients (numbers,
  `ⅈ`, symbols, sums, products, natural powers) become sparse polynomials over
  the Gaussian integers (rows or the whole matrix cleared of denominators).
  Exponent vectors pack into one key in mixed radix, each variable's radix one
  more than the largest degree the computation can reach (twice the minor bound
  for elimination, `n` times the entry degree for Berkowitz), so a monomial
  product is a key sum and the lexicographic order is the key order. Products
  and exact quotients accumulate in a dense array indexed by key (up to 2^16
  keys; larger domains use the expression path). Coefficients stay in `i128`
  until they overflow into arbitrary-precision integers. `ⅈ² = −1` is part of
  the coefficient arithmetic, so every zero test decides.
- **Algorithms on the domain**: fraction-free Bareiss for determinants (and the
  square full-rank test of row reduction); fraction-free Gauss-Jordan for row
  reduction, rank, null spaces, inverses (on `[M | I]`) and square solves (on
  `[M | b]`), whose pivot rows end at `D·I` so the result is the right block over
  `D`; Berkowitz for characteristic polynomials. Pivot choice keeps the
  expression path's rule (a row whose Gauss-Jordan value is a number first).
- **Writing back**: polynomials are written as expanded sums once; quotients
  that are numbers are written `a + b·ⅈ`; other quotients are written exactly as
  `cancel` writes them (`domain/lowest_terms.rs`: primitive parts, gcd from the
  polynomial core with `ⅈ` as a generator, denominator leading coefficient
  positive, generators in canonical order), without reading expressions back.
  Guards are unchanged: `det ≠ 0` for inverses, solves, and full-rank
  reductions, and the cancelled Gauss-Jordan pivot values `D_k / D_(k−1)` for
  other reductions.
- Entries outside the domain (functions, roots, negative powers) keep the
  expression path in `symbolic/`.

## A/B

`just bench --compare e581ca3 --only slow_benchmarks.matrices` (main at the
start of the branch against `da905e5`), 5 processes per build × 9 runs,
alternating, release, instructions of the measured region. Every workload is
called faster; per-workload noise 0.1% to 2.3%. symrs and SymPy are the stored
references (harness floor subtracted). For `C`, "Before" gave the old (now
changed) result text.

| Workload | Before (`e581ca3`) | After | After / before | symrs | Before ÷ symrs | After ÷ symrs | After ÷ SymPy |
|---|---:|---:|---:|---:|---:|---:|---:|
| `TimeDetBerkowitz.time_A[0]` | 13,563,153 | 413,507 | 0.030 | 3,651,956 | 3.71 | 0.113 | 0.0011 |
| `TimeDetBerkowitz.time_B[0]` | 20,570,820 | 319,530 | 0.016 | 6,145,528 | 3.35 | 0.052 | 0.0003 |
| `TimeDetBerkowitz.time_C[0]` | 26,378,884 | 661,872 | 0.025 | 8,667,428 | 3.04 | 0.076 | 0.0000 |
| `TimeDetBerkowitz.time_D[0]` | 313,718,740 | 5,694,533 | 0.018 | 9,138,116 | 34.33 | 0.623 | 0.0040 |
| `TimeDetBareiss.time_A[0]` | 12,460,195 | 405,698 | 0.033 | 2,316,917 | 5.38 | 0.175 | 0.0178 |
| `TimeDetBareiss.time_B[0]` | 20,231,174 | 318,642 | 0.016 | 4,041,221 | 5.01 | 0.079 | 0.0031 |
| `TimeDetBareiss.time_C[0]` | 26,253,683 | 625,714 | 0.024 | 21,093,316 | 1.24 | 0.030 | 0.0017 |
| `TimeDetBareiss.time_D[0]` | 313,545,379 | 5,528,020 | 0.018 | 2,180,348,420 | 0.14 | 0.003 | 0.0001 |
| `TimeDetLU.time_A[0]` | 12,382,959 | 394,533 | 0.032 | 1,606,842 | 7.71 | 0.246 | 0.0059 |
| `TimeDetLU.time_B[0]` | 20,095,523 | 309,741 | 0.015 | 8,363,912 | 2.40 | 0.037 | 0.0011 |
| `TimeDetLU.time_C[0]` | 26,038,606 | 625,738 | 0.024 | 278,909,599 | 0.09 | 0.002 | 0.0000 |
| `TimeDetLU.time_D[0]` | 313,342,573 | 5,529,799 | 0.018 | 14,485,514 | 21.63 | 0.382 | 0.0115 |
| `TimeCharPoly.time_A[0]` | 12,454,273 | 866,437 | 0.070 | 3,183,012 | 3.91 | 0.272 | 0.0297 |
| `TimeCharPoly.time_B[0]` | 20,190,131 | 829,143 | 0.041 | 5,208,586 | 3.88 | 0.159 | 0.0202 |
| `TimeCharPoly.time_C[0]` | 26,375,981 | 900,285 | 0.034 | 3,248,892 | 8.12 | 0.277 | 0.0355 |
| `TimeCharPoly.time_D[0]` | 331,379,447 | 6,971,182 | 0.021 | 45,664,123 | 7.26 | 0.153 | 0.0126 |
| `TimeRREF.time_A[0]` | 38,365,174 | 1,247,298 | 0.033 | 2,612,318 | 14.69 | 0.477 | 0.0017 |
| `TimeRREF.time_B[0]` | 56,073,763 | 1,033,829 | 0.018 | 4,257,382 | 13.17 | 0.243 | 0.0014 |
| `TimeRREF.time_C[0]` | 125,678,295 | 1,827,074 | 0.015 | 31,821,944 | 3.95 | 0.057 | 0.0033 |
| `TimeRREF.time_D[0]` | 616,918,146 | 10,861,438 | 0.018 | 221,837,258 | 2.78 | 0.049 | – |
| `TimeRank.time_A[0]` | 19,390,710 | 612,354 | 0.032 | 2,081,400 | 9.32 | 0.294 | 0.0008 |
| `TimeRank.time_B[0]` | 28,813,281 | 511,670 | 0.018 | 3,528,893 | 8.16 | 0.145 | 0.0007 |
| `TimeRank.time_C[0]` | 63,720,747 | 929,109 | 0.015 | 19,464,621 | 3.27 | 0.048 | 0.0027 |
| `TimeRank.time_D[0]` | 313,417,173 | 5,617,202 | 0.018 | 221,649,579 | 1.41 | 0.025 | 0.0000 |
| `TimeNullSpace.time_A[0]` | 19,489,411 | 679,134 | 0.035 | 3,067,477 | 6.35 | 0.221 | 0.0009 |
| `TimeNullSpace.time_B[0]` | 28,867,534 | 595,543 | 0.021 | 4,358,524 | 6.62 | 0.137 | 0.0008 |
| `TimeNullSpace.time_C[0]` | 63,890,727 | 984,658 | 0.015 | 32,326,703 | 1.98 | 0.030 | 0.0017 |
| `TimeNullSpace.time_D[0]` | 313,385,454 | 5,617,045 | 0.018 | 232,991,610 | 1.35 | 0.024 | – |
| `TimeInvGE.time_A[0]` | 10,922,152 | 1,167,219 | 0.107 | 21,103,188 | 0.52 | 0.055 | 0.0011 |
| `TimeInvGE.time_B[0]` | 11,503,802 | 1,181,878 | 0.103 | 26,542,817 | 0.43 | 0.045 | 0.0012 |
| `TimeInvGE.time_C[0]` | 11,104,113 | 509,327 | 0.046 | 7,908,892 | 1.40 | 0.064 | 0.0026 |
| `TimeInvGE.time_D[0]` | 31,033,064 | 4,636,332 | 0.149 | 177,510,897 | 0.17 | 0.026 | 0.0009 |
| `TimeInvLU.time_A[0]` | 10,920,691 | 1,149,890 | 0.105 | 8,087,241 | 1.35 | 0.142 | 0.0016 |
| `TimeInvLU.time_B[0]` | 11,490,645 | 1,181,861 | 0.103 | 8,258,717 | 1.39 | 0.143 | 0.0017 |
| `TimeInvLU.time_C[0]` | 11,090,493 | 509,327 | 0.046 | 2,804,881 | 3.95 | 0.182 | 0.0065 |
| `TimeInvLU.time_D[0]` | 31,019,314 | 4,636,051 | 0.149 | 31,193,806 | 0.99 | 0.149 | 0.0039 |
| `TimeGaussJordanSolve.time_A[0]` | 8,130,869 | 553,145 | 0.068 | 11,923,256 | 0.68 | 0.046 | 0.0006 |
| `TimeGaussJordanSolve.time_B[0]` | 8,127,475 | 588,436 | 0.072 | 14,744,539 | 0.55 | 0.040 | 0.0007 |
| `TimeGaussJordanSolve.time_C[0]` | 9,560,080 | 325,142 | 0.034 | 5,578,067 | 1.71 | 0.058 | 0.0025 |
| `TimeGaussJordanSolve.time_D[0]` | 22,078,251 | 2,360,587 | 0.107 | 118,445,600 | 0.19 | 0.020 | 0.0007 |
| `TimeLUsolve.time_A[0]` | 8,130,972 | 553,139 | 0.068 | 2,647,177 | 3.07 | 0.209 | 0.0064 |
| `TimeLUsolve.time_B[0]` | 8,127,940 | 588,460 | 0.072 | 2,540,979 | 3.20 | 0.232 | 0.0057 |
| `TimeLUsolve.time_C[0]` | 9,560,213 | 325,175 | 0.034 | 2,091,152 | 4.57 | 0.156 | 0.0041 |
| `TimeLUsolve.time_D[0]` | 22,076,446 | 2,360,613 | 0.107 | 3,625,033 | 6.09 | 0.651 | 0.0184 |

## What each change bought

One-process runs at each commit (same workloads; instructions):

| Workload | Before | Domain, `cancel` through `ctx` (`0d4911c`) | Lowest terms in the domain (`f441e1d`) |
|---|---:|---:|---:|
| `TimeDetBerkowitz.time_D[0]` | 313,718,740 | 5,948,763 | 5,743,189 |
| `TimeCharPoly.time_D[0]` | 331,379,447 | 7,326,035 | 7,197,129 |
| `TimeRREF.time_A[0]` | 38,365,174 | 1,638,268 | 1,319,184 |
| `TimeRank.time_A[0]` | 19,390,710 | 808,550 | 638,325 |
| `TimeInvLU.time_A[0]` | 10,920,691 | 5,668,921 | 1,180,996 |
| `TimeInvLU.time_D[0]` | 31,019,314 | 17,030,276 | 4,773,098 |
| `TimeLUsolve.time_A[0]` | 8,130,972 | 2,216,509 | 567,213 |
| `TimeLUsolve.time_D[0]` | 22,076,446 | 7,001,824 | 2,424,910 |

The domain alone took every determinant, characteristic polynomial, rank, and
row reduction below symrs; inverses and solves were then dominated by
`cancel` through `ctx` (79% of `LUsolve D`: reading the quotient back from
expressions, square-free decomposition for its definedness guards), which the
second change removed (`LUsolve D` 1.93x → 0.67x symrs). The smaller changes in
`f441e1d` (tighter degree bounds per variable, boxed big coefficients) cut peak
memory, not instructions.

## Visible output changes

- **Complex numeric matrices (`C`)**: results in `ℚ(ⅈ)` are now written
  `a + b·ⅈ` instead of `cancel`'s quotient with `ⅈ` in the denominator, e.g. the
  first entry of `inverse(CD)` was `32·(-94304081·ⅈ + 2411449292)/(5181963469·ⅈ - …)`
  and is now `-31733264·ⅈ/3470993 - 26194832/3470993`. The old form was not
  canonical (it treated `ⅈ` as an indeterminate). The six changed expected
  results (`RREF C`, `NullSpace C`, `InvGE C`, `InvLU C`, `GaussJordanSolve C`,
  `LUsolve C`) were verified independently with exact Gaussian rational
  arithmetic in Python (RREF and pivots equal; null space vectors in the kernel
  and of the right count; inverse and solution equal) before storing.
- **Constant quotients in symbolic matrices** (an entry of an inverse, solve, or
  reduced form that is a number) are written `a + b·ⅈ` the same way; no stored
  workload has one with `ⅈ`.
- **Determinants and characteristic polynomials with `ⅈ`** no longer contain
  `(-1)^(3/2)`: the expression path's `expand` leaves `ⅈ³` unreduced (see open
  questions), so e.g. a 3 × 3 complex determinant came out as
  `-59·ⅈ + 6·(-1)^(3/2) - 22`; it is now `-65·ⅈ - 22`.
- Every other stored result is unchanged, including all `A`, `B`, and `D`
  results with their guards and the `cancel`-form quotients of `D`.

## Tests

- `tests/linear-algebra/domain.rs` (slow tier, seeded): determinants and
  characteristic polynomials equal the expanded cofactor expansion; inverses
  satisfy `M · M⁻¹ = I` and each entry with symbols is textually
  `cancel(adjugate / det)`; solutions satisfy `M·x = b`; row reductions rebuild
  their matrix (`M = M[:, pivots] · R`), rank equals the pivot count, and null
  space vectors are in the kernel; over numbers with `ⅈ`, symbols, and both. A
  regular-tier test keeps the expression path covered (`sin(t)`, `1/x`).
- `just test` on linear algebra, checking, and `cedar`; `just test-slow` on
  linear algebra; `just test-python`; clippy `-D warnings`.

## Open questions and findings

- **`(-1)^(3/2)` is never reduced to `-ⅈ`** (construction and `expand`):
  `expand((1 + I)·(2 + I)·(3 + I))` gives `11·ⅈ + (-1)^(3/2)`. The expression
  path's zero tests assumed `expand` reduces every power of `ⅈ`; matrices with
  `ⅈ` and other non-polynomial entries can still meet it. The fix belongs in
  core-functions' power construction (not this branch's files).
- **Rational functions over `ℚ(ⅈ)` have no canonical form yet**: `cancel` (and
  `lowest_terms`, which reproduces it) treats `ⅈ` as an indeterminate, so equal
  quotients can print differently. A gcd over the Gaussian integers would fix
  both.
- **`null_space` negates entries with `-(…)`**, e.g. `-(2610044601·ⅈ/5570364530 +
  9395686579/1114072906)` for `C`; writing the negated number directly would read
  better (pre-existing for symbolic entries).
- **Guard `1 ≠ 0`** appears on the expression path for `matrix((1/x, 1), (0, x))`
  (`inverse` and `row_reduce`); pre-existing, kept in the new test as is.
- **Runner flags**: `cedar::registry::every_declared_operation_resolves_to_its_own_implementation`
  is flagged at 192,172 → 2.2 million instructions, confirmed on rerun. It is the
  first test in its process to call `cedar::registry()`, a lazy `OnceLock`, so
  it pays for building the registry; nothing in this branch touches it. The
  linear-algebra tests' peak heap rose by 6 to 10 KB (the dense accumulator:
  the key space times 64 bytes); accepted.
