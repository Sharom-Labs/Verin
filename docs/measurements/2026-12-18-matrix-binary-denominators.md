# Retired instructions for clearing matrix denominators

Clearing denominators now accumulates the LCM across the coefficients
of a row or matrix, without building an intermediate LCM for each
entry. Equal denominators need no GCD. The LCM of two positive
word-sized powers of two is their maximum, and clearing a coefficient
denominator in that case takes an exact binary shift. Other
coefficients use the existing integer operations.

Paired release runs against `d4fa9a55`, using five process pairs and
five runs per process. Matrix setup and answer checking were outside
the measured region. In a 13-pair A/A run on that baseline, the three
variants of determinant C varied by at most 0.4% (their paired
within-run noise). No reference engine was rerun.

| Workload | Before | After | Change |
| --- | ---: | ---: | ---: |
| `TimeDetBareiss.time_C[0]` | 407,129 | 363,255 | −10.8% |
| `TimeRREF.time_C[0]` | 1,273,931 | 1,184,230 | −7.0% |
| `TimeRank.time_C[0]` | 653,464 | 608,658 | −6.9% |

A comparison with the pre-printing baseline `fe8f4e2b` puts the
same determinant at 398,226 → 363,483, down 8.7% overall.
