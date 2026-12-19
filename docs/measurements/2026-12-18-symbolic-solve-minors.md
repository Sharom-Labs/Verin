# Retired instructions for shared minors in small symbolic solves

In small sparse polynomial systems, fraction-free elimination still
forms products of two minors and divides the larger polynomial back
by the previous pivot. For one right-hand side, compute the square
minors of the augmented matrix by Laplace expansion down the rows.
Each smaller column-subset minor is computed once and reused by every
larger subset that contains it. Apply the sign of the column permutation when moving the right-hand
side from the last column into the slot it replaces.
This avoids intermediate polynomial division. The solver still writes
expanded quotients in lowest terms, with the original determinant guard.

The subset table grows exponentially, so this path is bounded to four
rows and used only with the sparse polynomial accumulator. Other
systems keep fraction-free elimination.

Paired release counts: five process pairs, five measured runs each.
The same selection's A/A median absolute log ratio was 0.0029.
The region counts CAS work only, including the expanded result but
excluding input construction and answer verification. Reference systems
were not rerun.

| Workload | Before | After | Change |
| --- | ---: | ---: | ---: |
| `TimeMatrixSolvePyDyFast.time_LUsolve[0]` | 272,985 | 261,898 | −4.06% |
| `TimeMatrixSolvePyDyFast.time_LUsolve[1]` | 3,054,097 | 2,654,881 | −13.07% |
| `TimeMatrixSolvePyDyFast.time_LUsolve[2]` | 97,672,303 | 67,416,431 | −30.98% |
