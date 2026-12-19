# Retired instructions for reading a matrix entry

Reading one explicit matrix entry flattened every row into a temporary
vector. A matrix's rows are already stored as equal-length tuples. Borrow
those rows and read the single tuple containing the entry. An out-of-range
row still uses the first tuple, if any, to report the matrix's width. The
operation keeps its guards and its deferred-matrix shortcuts.

Paired release measurements against `a5a2fdb1`, nine process pairs and
nine measured runs per process. Only CAS work is counted, not matrix
construction or result checking. The matrix-entry A/A variation was at
most 2.15% across these workloads. All four answer checks matched. No
reference systems were rerun.

| `TimeMatrixGetItem` workload | Before | After | Change |
| --- | ---: | ---: | ---: |
| Mutable dense | 154,287 | 56,079 | −63.65% |
| Immutable dense | 154,054 | 55,879 | −63.73% |
| Mutable sparse | 154,054 | 55,879 | −63.73% |
| Immutable sparse | 154,054 | 55,879 | −63.73% |

The workload names are the source suite's four matrix types. They all
read the same explicit matrix in this engine.
