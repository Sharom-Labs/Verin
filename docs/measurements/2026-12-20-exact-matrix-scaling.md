# Dense exact solve, rank and spectra

Follow-up to [the exact matrix gap closure](2026-12-20-exact-matrix-gap-closures.md).
At the stacked baseline (`a25d58f3`), the original 100×100 LU solve, 80×100 rank,
characteristic polynomial and eigenvalue losses had already become wins on the
recorded points. The larger three-right-side solve still trailed Mathematica.
The new pairs rerun those cases against the stacked baseline rather than taking
credit for the earlier gains.

## Exact mechanisms

- **Solve with a narrow right block.** A single forward elimination in each
  word-prime image supplies both the determinant and the triangular system.
  Back substitution updates only the right side. Reconstruct the determinant
  and the Cramer numerators together; the row norms bound all the minors.
  With several right sides and bounded word entries, reuse one modular
  inverse to lift base-prime digits instead, then use the exact determinant
  for signed reconstruction. The short certified solve still takes priority,
  and singular images fall back to the general exact solve.
- **Rank.** A full-rank image still decides at once. If the earliest image
  basis has coordinates too large to lift, try short vectors first, choosing
  rows or columns by their median L1 norm. A second image with the same
  profile proposes wider rational coordinates. The image only proves the
  lower bound; exact residuals on every row prove the upper bound. If that
  fails, the original minor-bound proof still decides rank.
- **Characteristic polynomial.** The left shears in a Hessenberg step
  commute; they all use the same pivot row. Apply those first, then combine
  the matching right shears into a contiguous dot for each row. Sparse
  steps retain scalar updates. The arithmetic and CRT bounds are unchanged.
- **Split spectra.** After an exact factorization into linear factors, sort
  the exact rational roots and emit each at its factor's multiplicity.
  Mixed algebraic spectra and recorded evidence still use root isolation.

## Paired measurements

Three blocks alternate the stacked baseline, new build and Mathematica 15.0.0.
Each side runs twice after a warm-up; report the six-sample median, subtracting
the counter floor and excluding setup, printing and verification. The solves
were rerun with the final lifting implementation; the rank and spectrum code
was unchanged from the first checked pairs. The two builds
produce the same exact answers; Mathematica passes the exact same-case checks.

| Exact case | Baseline ms | New ms | Mathematica ms | Baseline M instr. | New M instr. | Mathematica M instr. |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Corpus LU solve, 100×100 | 0.546 | 0.561 | 4.599 | 8.910 | 8.793 | 63.875 |
| Suite LU solve, 72×72 | 0.292 | 0.274 | 1.894 | 3.955 | 3.849 | 25.966 |
| Synthetic three-RHS solve, 96×96 | 12.046 | 7.409 | 8.642 | 305.562 | 168.281 | 120.605 |
| Suite rank, 80×100 | 2.666 | 2.690 | 12.552 | 63.702 | 30.854 | 203.761 |
| Corpus rank, 72×72 | 0.924 | 0.957 | 5.278 | 18.113 | 10.869 | 74.362 |
| Synthetic rank, 96×96 | 2.677 | 0.908 | 19.221 | 67.157 | 14.968 | 352.327 |
| Suite characteristic polynomial, 30×30 | 0.323 | 0.293 | 11.835 | 6.805 | 5.961 | 222.448 |
| Corpus characteristic polynomial, 36×36 | 0.526 | 0.453 | 18.252 | 12.903 | 10.746 | 419.042 |
| Rational symmetric characteristic polynomial, 36×36 | 1.466 | 1.094 | 36.737 | 28.508 | 24.127 | 475.316 |
| Suite split spectrum, 24×24 | 0.617 | 0.530 | 26.763 | 8.195 | 6.645 | 315.560 |
| Corpus split spectrum, 24×24 | 0.384 | 0.312 | 20.460 | 6.048 | 4.939 | 318.519 |
| Rational symmetric spectrum, 24×24 | 0.718 | 0.616 | 30.442 | 11.386 | 9.559 | 507.232 |
| Suite algebraic spectrum, 28×28 | 2.572 | 2.711 | 37.854 | 35.534 | 35.381 | 549.034 |

The synthetic solve is now faster in elapsed time and uses 45% fewer
instructions than the baseline. It still uses more instructions than Mathematica.
The 80×100 rank case roughly halves its instruction count; its paired time is
flat against the stacked baseline. Both split-spectrum families improve; the
mixed algebraic case remains much faster than Mathematica without a further
wall-time win against the stacked baseline.

## Near-second matrix ladders

All eleven suite/corpus workloads retain their original inputs and points. The
added sizes use whole blocks of the same source fixture; the same invertible
integer mixes preserve rank, solutions or spectra as appropriate. Start the
scaling comparison at the following reference points, or select an adjacent
rung if a fresh Mathematica calibration differs. For the rectangular suite
rank and null space the size is the width. These reference timings size
the comparison; they are not Verin speed verdicts.

| Workload | Start at size | Mathematica s | Mathematica M instr. |
| --- | ---: | ---: | ---: |
| `suite_lu_solve` | 720 | 1.050 | 10396.1 |
| `corpus_lu_solve` | 660 | 1.120 | 9435.3 |
| `suite_nullspace` | 300 | 0.921 | 14351.9 |
| `corpus_nullspace` | 420 | 0.885 | 25240.6 |
| `suite_rank` | 400 | 1.124 | 17916.5 |
| `corpus_rank` | 450 | 1.321 | 32430.7 |
| `suite_charpoly` | 120 | 1.307 | 41656.4 |
| `corpus_charpoly` | 108 | 0.995 | 28000.2 |
| `suite_algebraic_eigenvalues` | 105 | 1.064 | 22412.3 |
| `suite_eigenvalues` | 117 | 1.236 | 33552.5 |
| `corpus_eigenvalues` | 108 | 0.885 | 27128.5 |

Run an individual point with, for example:

```sh
just bench-mathematica sweeps --point suite_rank:400
```

## Small-test regression check

The regular-tier runner compared 99 tests in `verin-linear-algebra` and
`verin-algebraic-numbers` against a separate baseline from `main`, with
`--fail-on-regression`. There were no instruction or memory regressions.
The paired fields include retired instructions, allocations, allocated bytes
and peak heap and engine memory. A separate alternating run of the 79 regular
linear-algebra tests against `a25d58f3` also stayed within the instruction and
memory thresholds.

For five representative large cases (the two solves, suite rank, corpus
characteristic polynomial and suite algebraic spectrum), the median peak
process RSS changed by less than 1.4% in either direction over six alternate
runs. This process-level measure includes setup and is separate from the
runner's deterministic test memory fields.

The 139 targeted Python tests passed. A broader invocation also ran the
interrupt tests: three failed with “the watcher did not deliver the test
interrupt.” Rebuilding and running those same three tests on `main` at
`51635240` reproduced all three failures, so they are not attributed to this
change.
