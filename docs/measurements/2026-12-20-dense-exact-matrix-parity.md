# Wall-clock parity on larger exact matrices

The largest confirmed loss in this screen was the determinant of a dense
48×48 Gaussian-rational matrix: 66.9 ms versus 13.9 ms. The inverse did not
share the deficit. The determinant now evaluates at the two roots of −1 in
each split prime field and reconstructs its exact real and imaginary parts;
this replaces fraction-free elimination on growing Gaussian integers.

## Method

Each case used three paired blocks of two measured calls, alternating the
order of Verin and Mathematica 15.0.0 on an Apple M2. Each side warmed
the same operation once per block. Setup, result rendering, and exact answer
checks were outside the timing boundary. The generators and checks are
available through
`just bench-mathematica sweeps` as `determinant_gaussian_dense`,
`inverse_gaussian_dense`, `determinant_rational_mixed`, and
`inverse_rational_mixed`. All matrices are strictly diagonally dominant.
All 12 results agreed exactly, including the complete inverse matrices.

```sh
just bench-mathematica sweeps --only determinant_gaussian_dense \
  --only inverse_gaussian_dense --only determinant_rational_mixed \
  --only inverse_rational_mixed --store target/dense-exact-matrix-parity.json
```

The baseline was `59de9a45`. The table ranks by descending difference of
paired-block medians, in milliseconds. A positive loss is confirmed only
when the smallest Verin block median exceeds the largest Mathematica block
median by more than 2% of the Mathematica median (and at least 2 µs).

| Case | Size | Verin (ms) | Mathematica (ms) | Loss (ms) | Confirmed loss |
| --- | ---: | ---: | ---: | ---: | :---: |
| Gaussian-rational determinant | 48 | 66.855 | 13.895 | +52.960 | yes |
| Gaussian-rational determinant | 32 | 15.114 | 3.366 | +11.747 | yes |
| Mixed-denominator rational determinant | 64 | 33.588 | 28.853 | +4.734 | — |
| Gaussian-rational determinant | 24 | 5.295 | 1.343 | +3.952 | yes |
| Mixed-denominator rational determinant | 32 | 4.619 | 3.587 | +1.032 | — |
| Mixed-denominator rational determinant | 48 | 11.851 | 13.961 | -2.110 | — |
| Mixed-denominator rational inverse | 32 | 17.504 | 21.755 | -4.250 | — |
| Mixed-denominator rational inverse | 48 | 120.209 | 201.644 | -81.434 | — |
| Mixed-denominator rational inverse | 64 | 376.461 | 590.311 | -213.850 | — |
| Gaussian-rational inverse | 24 | 29.294 | 245.665 | -216.372 | — |
| Gaussian-rational inverse | 32 | 82.829 | 794.403 | -711.574 | — |
| Gaussian-rational inverse | 48 | 716.645 | 4183.770 | -3467.126 | — |

## After the change

For each size, three new blocks rotated the baseline, the split-prime
implementation (`48153182`), and Mathematica through the measurement order.
The table reports medians across the six calls per implementation. All three
agreed exactly. The mixed-denominator rational determinant is an
unchanged-path control.

| Case | Size | Baseline (ms) | Candidate (ms) | Mathematica (ms) | Candidate / baseline instructions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Gaussian-rational determinant | 24 | 5.681 | 0.473 | 1.304 | 0.072× |
| Gaussian-rational determinant | 32 | 16.758 | 0.969 | 3.552 | 0.049× |
| Gaussian-rational determinant | 48 | 70.969 | 3.047 | 20.620 | 0.033× |
| Mixed-denominator rational determinant | 48 | 11.096 | 11.119 | 7.477 | 0.999× |

The candidate was faster than Mathematica in every block at all three
Gaussian sizes. At size 48, the two Verin revisions differed by about 23×
in elapsed time and 31× in instructions in the confirmation run.
