# Retired instructions for symbolic solve quotients

Exact polynomial division cannot become inexact after substituting an
integer for every generator. Test the inexpensive specialization at all
ones before a large trial division; an inconclusive test keeps the full
exact calculation. After division has proved inexact, clear the scratch
accumulator without processing its remaining keys in monomial order.
When writing a quotient, reuse term scratch storage and common low
powers within each expanded polynomial.

Paired release counts against `76e3f9de`, five process pairs and five
runs per process. For these two solves, the same selection's A/A median
ratios differed from 1 by less than 0.15%, with noise below 1%. The
counted region is the solve, including conversion back to expanded
lowest terms but excluding matrix setup and answer checking. No
reference engine was rerun.

| Workload | Before | After | Change |
| --- | ---: | ---: | ---: |
| `TimeMatrixSolvePyDyFast.time_LUsolve[1]` | 3,246,752 | 3,066,912 | −5.54% |
| `TimeMatrixSolvePyDyFast.time_LUsolve[2]` | 102,234,986 | 98,095,991 | −4.05% |

The stored symrs number for `[1]` is 2,179,363 instructions. Verin still
trails that number while producing expanded lowest terms.
