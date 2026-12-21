# Exact matrix comparisons on suite and corpus inputs

Compared 33 cases with Mathematica 15.0.0 on Apple M2. The first point in
each series is the named test or corpus matrix (for specialized corpus
matrices, at the stated exact value). Larger inputs use direct sums and
integer row/column operations that preserve rank, or integer similarity
transforms that preserve the spectrum. Spectral blocks are shifted by
integers before mixing. The original test and the lifts are separate
points, not claimed to be identical workloads.

- Suite solve: `sympy/matrices/tests/test_solvers.py::test_LUsolve`, first
  matrix and right-hand side. Suite rank and null space:
  `test_subspaces.py::test_nullspace_one` (4×5 with rank 3). Its larger
  points are 32×40 and 80×100, named by column count in the table.
- Suite characteristic polynomial and split spectrum: the 3×3 example
  in `test_eigen.py::test_eigenvals`. The algebraic spectrum uses
  `test_eigen.py::test_eigenvals_7x7` and retains quintic roots at the larger
  points. Suite fixtures are from SymPy revision
  `4e574a3010fced64c0385eb720d6cf5c2860f249` (BSD; `LICENSES/SymPy.txt`).
- Corpus: `matrix_solve.rs`'s `BIG` (solve); matrix B at `x = 0` (rank and
  null space), and matrix A at `x = 2` (characteristic polynomial and
  spectrum), from `linear_algebra.rs` in the benchmark programs.

The timed operation excludes input construction, printing and exact
checks. Solve compares both answers and tests the residual; null space
checks exact annihilation, independent vectors and the known dimension.
Rank and characteristic polynomials are checked against independent
exact witnesses. Eigenvalues are compared as multisets including
multiplicities, using exact algebraic equality for the quintic roots.
The Verin spectrum path computes the characteristic polynomial and then
finds all roots.

## Baseline ranked by milliseconds lost

The table uses medians of three paired blocks, two warm calls per side
per block after warm-up, with alternating engine order. A loss is marked
confirmed only when the ranges of block medians are disjoint by more than
2% of the Mathematica median and 2 µs. A positive median difference alone
is not a confirmed loss.

| Sweep and size | Verin (ms) | Mathematica (ms) | Loss (ms) | Confirmed loss |
| --- | ---: | ---: | ---: | :---: |
| `suite_nullspace:100` | 893.432 | 22.053 | +871.378 | yes |
| `corpus_nullspace:72` | 144.097 | 3.768 | +140.329 | yes |
| `suite_nullspace:40` | 20.829 | 1.596 | +19.234 | yes |
| `corpus_nullspace:36` | 9.010 | 0.820 | +8.191 | yes |
| `corpus_lu_solve:100` | 12.066 | 4.802 | +7.264 | yes |
| `suite_rank:100` | 17.334 | 11.371 | +5.963 | yes |
| `corpus_rank:72` | 8.003 | 4.949 | +3.054 | yes |
| `corpus_charpoly:36` | 25.775 | 23.478 | +2.297 | — |
| `suite_lu_solve:72` | 3.612 | 1.756 | +1.855 | yes |
| `suite_charpoly:30` | 10.313 | 9.522 | +0.790 | — |
| `corpus_lu_solve:40` | 0.740 | 0.514 | +0.226 | yes |
| `suite_lu_solve:3` | 0.006 | 0.030 | -0.024 | — |
| `suite_rank:5` | 0.005 | 0.030 | -0.026 | — |
| `corpus_nullspace:6` | 0.014 | 0.068 | -0.054 | — |
| `corpus_rank:6` | 0.005 | 0.066 | -0.061 | — |
| `suite_nullspace:5` | 0.011 | 0.088 | -0.077 | — |
| `corpus_rank:36` | 0.676 | 0.764 | -0.088 | — |
| `suite_charpoly:3` | 0.005 | 0.147 | -0.142 | — |
| `suite_eigenvalues:3` | 0.029 | 0.226 | -0.197 | — |
| `corpus_lu_solve:10` | 0.038 | 0.273 | -0.235 | — |
| `corpus_charpoly:6` | 0.017 | 0.331 | -0.315 | — |
| `suite_rank:40` | 0.680 | 1.056 | -0.376 | — |
| `suite_lu_solve:30` | 0.347 | 1.371 | -1.023 | — |
| `suite_charpoly:15` | 0.672 | 1.700 | -1.028 | — |
| `corpus_eigenvalues:6` | 0.053 | 1.113 | -1.060 | — |
| `corpus_charpoly:18` | 1.353 | 2.524 | -1.172 | — |
| `suite_algebraic_eigenvalues:7` | 0.154 | 1.613 | -1.459 | — |
| `suite_eigenvalues:12` | 0.352 | 4.603 | -4.251 | — |
| `corpus_eigenvalues:12` | 0.289 | 5.123 | -4.834 | — |
| `suite_algebraic_eigenvalues:14` | 0.798 | 8.447 | -7.650 | — |
| `corpus_eigenvalues:24` | 4.992 | 24.018 | -19.025 | — |
| `suite_eigenvalues:24` | 4.639 | 23.930 | -19.291 | — |
| `suite_algebraic_eigenvalues:28` | 9.733 | 37.485 | -27.752 | — |

To run the exact checks and sweeps locally:

```sh
just bench-mathematica sweeps --only suite_ --only corpus_ \
  --store target/real-exact-matrix-sweeps.json
just bench-mathematica wall-report --store target/real-exact-matrix-sweeps.json
```

## Fixing the largest gap: exact null space

A modular elimination proposes independent rows and pivot columns. Their
minor is nonsingular over the rationals because it is nonsingular modulo
the prime. An exact multimodular solve expresses the free columns in terms
of the pivot columns on those rows. The remaining rows are checked with
integer arithmetic and a common denominator. A separate echelon check
makes sure the prime did not hide an earlier pivot. Failed checks fall back
to rational elimination; requests for an explicit row transform keep the
existing path.

The final three-way rerun rotated baseline, new implementation and
Mathematica in three blocks. Times and instruction ratios below use the
medians of the six calls per side. Both Verin revisions produced the same
basis; the independently computed Mathematica bases spanned the same
exact kernels.

| Null space | Baseline (ms) | New (ms) | Mathematica (ms) | New / baseline instructions |
| --- | ---: | ---: | ---: | ---: |
| Suite, 80×100 | 898.086 | 11.316 | 23.409 | 0.0155× |
| Corpus, 72×72 | 142.197 | 6.426 | 3.764 | 0.0467× |
| Earlier synthetic sweep, 96×96 | 2423.919 | 16.582 | 21.060 | 0.0079× |

The largest suite-derived and synthetic null-space gaps are closed; the
72×72 corpus case still trails by about 2.7 ms. The largest remaining
confirmed corpus-derived baseline loss is the 100×100 solve (7.3 ms),
which uses a separate path. The 36×36 rational symmetric characteristic
polynomial remains the largest gap in the earlier synthetic screen.
