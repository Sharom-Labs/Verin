# Retired instructions for exact linear solves with narrow right-hand sides

The PyDy pendulum workloads solve systems with symbolic entries and one
right-hand side. Their profiles spent much of the measured solve in
polynomial multiplication and exact division during fraction-free
Gauss–Jordan elimination. The result is written in expanded lowest terms;
the stored symrs results do not use that representation.

For fewer right-hand sides than rows, use forward Bareiss elimination to
obtain an upper triangular system `U X = B`, then compute `N = D X`
backwards, with `D` the final pivot. Each step accumulates
`D B[i] − Σ U[i,j] N[j]` before dividing by `U[i,i]`. The entries of `N`
are the corresponding Cramer minors (with the row permutation included),
so the division is exact. The solver writes the same reduced quotients and
keeps the same determinant guard. For wider right-hand sides, including
matrix inversion, the existing Gauss–Jordan path remains in use.

## Measurement

Paired release comparison against `7192b80c1c`, five processes per build and
nine measured runs per process, across the existing solve, inverse, and
sparse-system workloads. Counts are for the measured CAS work only;
startup, input construction and answer checking are excluded. The global
A/A median absolute log ratio was 0.0047. None of the 42 workloads in this
comparison was flagged slower. No reference system was rerun.

| PyDy workload | Before | After | Change | Stored symrs | Stored SymPy |
| --- | ---: | ---: | ---: | ---: | ---: |
| `TimeMatrixSolvePyDyFast.time_LUsolve[0]` | 281,357 | 272,021 | −3.32% | 785,097 | 16,542,885 |
| `TimeMatrixSolvePyDyFast.time_LUsolve[1]` | 3,730,189 | 3,285,929 | −11.91% | 2,179,363 | 56,627,174 |
| `TimeMatrixSolvePyDyFast.time_LUsolve[2]` | 154,105,581 | 103,277,311 | −32.98% | 5,285,217 | 152,776,097 |

Both reference outliers now beat the stored SymPy counts. The expanded
solutions still take more instructions than symrs on those two systems.
