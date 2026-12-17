# Benchmarks at the end of the first night (2026-12-17)

`just bench` on main `f2e6c8f`, release, cache off, 3 processes × 9 runs, quiet machine
(calibration 1.12×). Instructions; ratios are Cedar over the stored reference runs
(symrs `cee6b93`, 2026-12-13 screening run; SymPy 1.14.0), both with their harness floor
subtracted. Below 1 means Cedar does less work.

| | Workloads | Correct | Geometric mean | Slower than the reference |
|---|---:|---:|---:|---:|
| Cedar ÷ symrs | 178 | 178 | 0.121 | 0 |
| Cedar ÷ SymPy | 176 | 176 | 0.023 | 0 |

Closest to symrs: SUBRES_LinearDense[1] 0.87, `time_neg` 0.81, `time_Add_xy` 0.72,
GaussInt gcd[0] 0.71. The smallest items include a Python call into the engine in the
references but not in Cedar's numbers, so their ratios flatter Cedar.

Areas covered: core arithmetic (13), printing (12), expand and gcd (14 + 33 gcd variants),
pseudo-remainders and subresultants (54), Gaussian gcd (9), many-generator polynomials (8),
matrices (44). 743 − 95 − 44 corpus items remain blocked (see `benchmarks/blocked.json`).
Full results: `<git-common-dir>/cedar-benchmark-results/Mac-macos-aarch64/2026-12-17T105915Z-f2e6c8fc3100.json`.
