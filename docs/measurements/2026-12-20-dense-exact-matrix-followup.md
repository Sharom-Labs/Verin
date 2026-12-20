# Dense exact matrix follow-up

## Final paired rerun

All 12 exact determinant and inverse cases agreed with Mathematica 15.0.0
on an Apple M2. Each entry is the median of three paired-block medians,
with two measured calls per side in a block. The order was rotated (with
the pre-change Verin binary included for the Gaussian determinant retests).
Each side warmed up before measuring. These runs used the shared Mathematica
slot during a gate, so a loss is confirmed only if the block medians
separate by more than 2% of Mathematica's median and 2 µs. Input setup,
rendering, and answer checks were outside timing.

| Operation | Size | Verin (ms) | Mathematica (ms) | Loss (ms) | Confirmed loss |
| --- | ---: | ---: | ---: | ---: | :---: |
| Mixed-denominator rational determinant | 64 | 32.850 | 20.207 | +12.643 | yes |
| Mixed-denominator rational determinant | 48 | 11.547 | 8.976 | +2.570 | yes |
| Mixed-denominator rational determinant | 32 | 2.717 | 2.988 | -0.272 | — |
| Gaussian-rational determinant | 24 | 0.564 | 1.472 | -0.908 | — |
| Gaussian-rational determinant | 32 | 0.804 | 3.519 | -2.716 | — |
| Mixed-denominator rational inverse | 32 | 24.037 | 29.072 | -5.034 | — |
| Gaussian-rational determinant | 48 | 2.058 | 17.025 | -14.967 | — |
| Mixed-denominator rational inverse | 48 | 126.307 | 176.362 | -50.055 | — |
| Mixed-denominator rational inverse | 64 | 386.229 | 573.759 | -187.530 | — |
| Gaussian-rational inverse | 24 | 36.487 | 235.934 | -199.448 | — |
| Gaussian-rational inverse | 32 | 84.660 | 759.274 | -674.614 | — |
| Gaussian-rational inverse | 48 | 389.080 | 4298.813 | -3909.734 | — |

The split-prime Gaussian determinant remained ahead at all three sizes. At
48×48 it took 2.06 ms versus 15.90 ms for Mathematica using medians of all
six calls, and retired 3.3% of the previous Verin implementation's
instructions. The 64×64 mixed-denominator rational determinant was the
next confirmed gap. Neither inverse family showed a confirmed deficit.

## Closing the mixed-denominator gap

Sampling the previous 64×64 path found that reducing the wide integer
matrix for each prime and dividing to form elimination factors dominated
the cost. The new reduction reads the signed input's magnitude directly and
uses Horner reduction with a fixed radix multiplier per prime. The pivot
reciprocal also uses one fixed multiplier per column. The exact row scales,
Hadamard bound, modular pivots, and signed reconstruction are unchanged.

In a new set of three-side blocks, exact answers from both revisions and
Mathematica agreed. The table gives the medians of six samples per side.

| Size | Baseline (ms) | Verin (ms) | Mathematica (ms) | Verin / baseline instructions |
| ---: | ---: | ---: | ---: | ---: |
| 32 | 2.621 | 1.578 | 2.053 | 0.435× |
| 48 | 11.068 | 5.721 | 11.221 | 0.425× |
| 64 | 37.185 | 17.059 | 29.945 | 0.442× |

At 64×64 the new result was faster than Mathematica in every block. The
64×64 mixed-denominator inverse retained the exact answer with 5% fewer
instructions; representative Gaussian, symbolic, and blocked real
determinants also retained their exact answers and instruction counts.

## Larger workloads

The added workloads cover exact dense solves with three right-hand sides,
rank and null space with one quarter of the rows dependent, and dense
rational symmetric matrices with independently known integer eigenvalues.
The eigenvalues use Verin's characteristic polynomial followed by finding
all roots. Both bases of each null space passed exact residual, independence,
and dimension checks. Every solve passed the exact residual check; every
rank, characteristic polynomial and eigenvalue multiset matched its
independent witness. These comparisons used the same paired-block statistic.

| Operation | Size | Verin (ms) | Mathematica (ms) | Loss (ms) | Confirmed loss |
| --- | ---: | ---: | ---: | ---: | :---: |
| Null space | 96 | 2223.031 | 20.550 | +2202.481 | yes |
| Characteristic polynomial | 36 | 2074.538 | 21.352 | +2053.186 | yes |
| Characteristic polynomial | 28 | 650.402 | 9.434 | +640.968 | yes |
| Null space | 64 | 415.119 | 6.085 | +409.034 | yes |
| Eigenvalues | 24 | 256.202 | 31.000 | +225.201 | yes |
| Characteristic polynomial | 20 | 106.938 | 3.845 | +103.092 | yes |
| Eigenvalues | 16 | 30.668 | 8.502 | +22.165 | yes |
| Null space | 32 | 18.610 | 1.466 | +17.144 | yes |
| Solve | 96 | 14.975 | 9.663 | +5.312 | yes |
| Characteristic polynomial | 12 | 5.176 | 0.993 | +4.183 | yes |
| Solve | 64 | 4.835 | 3.374 | +1.460 | — |
| Eigenvalues | 12 | 5.338 | 4.205 | +1.133 | — |
| Null space | 16 | 1.144 | 0.462 | +0.682 | yes |
| Solve | 32 | 0.845 | 0.692 | +0.153 | yes |
| Rank | 16 | 0.067 | 0.436 | -0.369 | — |
| Solve | 16 | 0.173 | 0.587 | -0.415 | — |
| Eigenvalues | 8 | 1.167 | 1.744 | -0.578 | — |
| Rank | 32 | 0.415 | 1.357 | -0.942 | — |
| Rank | 64 | 4.033 | 5.728 | -1.695 | — |
| Rank | 96 | 19.291 | 21.817 | -2.527 | — |

The largest newly observed loss is the 96×96 null space, followed by the
36×36 characteristic polynomial. These are both much larger than the
remaining gaps in the determinant and inverse screen.

```sh
just bench-mathematica sweeps --only matrix_solve_exact --only matrix_rank_exact \
  --only matrix_null_space_exact --only matrix_charpoly_exact --only matrix_spectrum_exact \
  --store target/larger-exact-matrix-sweeps.json
```
