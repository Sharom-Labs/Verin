# Dense expansion: a process cap in verification, not expansion

The [near-second comparison](2026-12-20-near-second-scaling.md) timed out
at `(x+y+z+1)^110`. The current engine already enumerates this support
by multinomial recurrence (`2b233f30`). The old slope of 7.18 in elapsed
time and 7.38 in instructions used historical, smaller observations;
the capped row did not time the operation.

On the current control (`b98fe7f1`), a full process still hit the same
10 s deadline. The rational point bypassed the integer-only fingerprint
path, so verification constructed and reduced a substituted rational
expression with 234,136 terms. The expansion itself took 0.52 s in the
uncapped run. Instead, use a common coordinate denominator, accumulate
the exact integer values by total degree, and evaluate those groups by
Horner's rule with one final rational reduction. The check still uses
the original rational point, not a cheaper substitute.

At degree 110, alternating A/B/B/A (one measured call per process)
gave **21.22 → 1.52 s** median process elapsed, with the same exact
fingerprint. A separate rerun with the original 10 s deadline timed out
on the control and checked successfully on the candidate. Measured
operation instructions were essentially unchanged (1.860 and 1.867
billion), as expected for a change outside the operation timer.

A fresh pair against Mathematica 15.0.0 checked the fingerprint at
all four sizes. Times below are operation-only medians of two samples
per engine, not process elapsed:

| Degree | Verin (s) | Mathematica (s) |
| ---: | ---: | ---: |
| 60 | 0.088 | 0.195 |
| 80 | 0.295 | 0.511 |
| 100 | 0.455 | 0.719 |
| 110 | 0.563 | 0.978 |

Log-log least-squares fits over these four sizes: elapsed **3.03 / 2.57**
and retired instructions **3.54 / 3.01** (Verin / Mathematica).
For the alternating A/B, the process-elapsed slope was **4.18 → 3.61**
and operation instruction slope **3.44 → 3.42**. The remaining
instruction slope is much closer to the cubic output growth than the
historic fit; the benchmark fix does not change the engine's scaling.
