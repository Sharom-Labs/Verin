# Exact matrix speed against Mathematica 15

The rational determinant and the rational and univariate polynomial inverse
sweeps reach instruction parity with Mathematica 15.0.0. Wall time is shown
separately: it depends on parallelism and system load, and is not the parity
criterion.

## Changes

- Large dense rational determinants use modular panel elimination after
  clearing row denominators. A panel update accumulates up to 16 products
  of 30-bit residues in a 64-bit word and reduces once. Distinct primes and
  Hadamard's bound determine when CRT recovery gives the signed determinant.
  Small and sparse inputs retain a single-column path.
- Rational inverses eliminate against an implicit identity, reconstruct the
  signed adjugate entries together, and restore the row scales on the right.
  For fractions sharing a denominator, a batch product modulo that denominator
  bounds the common factors that need to be sought in each numerator.
- Dense univariate inverses reconstruct the determinant and adjugate from
  modular evaluations. Singular evaluations are skipped when recovering the
  adjugate, the degrees and integer coefficient bounds establish uniqueness,
  and the result carries the determinant guard. Other polynomial matrices use
  fraction-free elimination without reading the entries a second time.

## Paired sweep

`9761eb7c` against `1532fa33` (`main`), using the input generators, release sweep runner,
retired-instruction counter and floor subtraction used by
[`just bench-mathematica`](../design/mathematica-comparison.md). Each side used
one warm-up and three measured calls in each of two processes, alternating
baseline/candidate then candidate/baseline. Verin's cache was off. The
Mathematica columns use the stored checked sweep medians. Every paired result
matched exactly at the sweep point. Numeric answers were also checked in
full against Mathematica, and the symbolic entries were compared as rational
functions, off the timed path.

The last two columns are retired-instruction ratios, with smaller being
better. The largest increase over the baseline is 1.7% on a tiny inverse,
within the observed spread and below the benchmark harness's 2% threshold.

| Sweep | Size | Verin ms | Mathematica ms | Verin / main | Verin / Mathematica |
|---|---:|---:|---:|---:|---:|
| `determinant_rational` | 10 | 0.039 | 0.249 | 1.004 | 0.335 |
| `determinant_rational` | 20 | 0.775 | 0.607 | 1.004 | 0.882 |
| `determinant_rational` | 40 | 0.814 | 1.250 | 0.259 | 0.499 |
| `determinant_rational` | 80 | 3.370 | 6.013 | 0.105 | 0.462 |
| `determinant_rational` | 120 | 14.297 | 16.188 | 0.082 | 0.582 |
| `determinant_rational` | 160 | 35.368 | 33.214 | 0.071 | 0.673 |
| `determinant_rational` | 240 | 163.580 | 102.019 | 0.060 | 0.840 |
| `inverse_polynomial` | 2 | 0.032 | 0.103 | 1.017 | 0.483 |
| `inverse_polynomial` | 3 | 0.078 | 0.233 | 0.997 | 0.651 |
| `inverse_polynomial` | 4 | 0.157 | 0.264 | 0.997 | 0.799 |
| `inverse_polynomial` | 5 | 0.296 | 0.496 | 0.994 | 0.860 |
| `inverse_polynomial` | 6 | 0.553 | 0.793 | 0.997 | 0.987 |
| `inverse_polynomial` | 8 | 1.023 | 1.531 | 0.674 | 0.714 |
| `inverse_polynomial` | 10 | 1.964 | 3.327 | 0.552 | 0.668 |
| `inverse_polynomial` | 12 | 3.983 | 7.806 | 0.479 | 0.617 |
| `inverse_polynomial` | 24 | 47.676 | 94.302 | 0.038 | 0.452 |
| `inverse_rational` | 5 | 0.059 | 0.141 | 0.972 | 0.740 |
| `inverse_rational` | 10 | 0.217 | 0.433 | 0.816 | 0.502 |
| `inverse_rational` | 20 | 1.289 | 1.698 | 0.312 | 0.473 |
| `inverse_rational` | 40 | 5.218 | 9.395 | 0.197 | 0.399 |
| `inverse_rational` | 60 | 14.725 | 33.638 | 0.161 | 0.337 |
| `inverse_rational` | 80 | 30.069 | 83.308 | 0.141 | 0.292 |
| `inverse_rational` | 120 | 160.385 | 472.614 | 0.135 | 0.245 |

At the originally flagged sizes `determinant_rational[240]`,
`inverse_polynomial[12]`, and `inverse_rational[60]`, the baseline's
instruction ratios against Mathematica were 13.91, 1.29, and 2.10. They
are now 0.840, 0.617, and 0.337, respectively. The 240-row determinant
still takes more wall time than Mathematica even though it retires fewer
instructions.

## Regression checks

The paired workload corpus covered 64 determinant, inverse, and solve
programs, with four alternating processes per build and five measured calls
per process. Every answer matched. Three workloads were faster, 61 were within
the benchmark harness's noise threshold, and none were slower beyond it.

All 208 arithmetic and linear-algebra Rust tests (including the slow tier)
and 87 Python linear-algebra tests passed. Formatting and targeted Clippy
passed, and `just extract-arithmetic --check` confirmed the extracted model
was unchanged.
