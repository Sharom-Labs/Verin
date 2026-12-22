# Five-second ranking: algebra and simplification

The table ranks the [comparison sweeps](../design/mathematica-comparison.md)
by the elapsed Verin/Mathematica ratio at the largest checked common size
in each family. A ratio above one is a loss. Mathematica was 15.0.0.
The Verin controls are `606411b2` for univariate GCD and `092dfebe` for the
other families, after the separate crossover and expansion fixes.

Calls were interleaved in alternating order, using fresh Verin processes,
no warm-up on the measured size, and the result cache off. Mathematica's
kernel was warmed on the smallest rung of each sweep. Each timed
invocation had a five-second watchdog. Times exclude input construction,
printing, and checking. On a retry the Wolfram input setup had its own
five-second deadline before the measured invocation. Suspended calls,
timeouts, and incomplete checks are not timings of completed work.
Each cell uses the median of the successful matched pairs. GCD retries
compared full coefficients to the planted divisor, up to a unit; the
other rows use the registered factor, decomposition, derivative, or
domain checks.

| Rank | Family | Largest matched size | Verin / Mathematica (s) | Ratio | Three fitted sizes | Wall slopes, V / M | Instruction slopes, V / M |
|---:|---|---:|---:|---:|---|---:|---:|
| 1 | Univariate GCD | 24,300 | 1.263 / 0.681 | 1.854 | 12,800, 16,000, 24,300 | 1.69 / 1.02 | 2.00 / 1.10 |
| 2 | Dense univariate factor | 900 | 0.523 / 3.301 | 0.158 | 480, 720, 900 | 1.95 / 1.81 | 2.06 / 2.34 |
| 3 | Swinnerton–Dyer factor | 7 | 0.0560 / 0.604 | 0.093 | 5, 6, 7 | 1.80 / 3.35 | 1.71 / 3.10 |
| 4 | Multivariate GCD | 30 | 0.132 / 1.709 | 0.077 | 20, 25, 30 | 3.48 / 3.00 | 3.41 / 3.10 |
| 5 | Multivariate factor | 29 | 0.0677 / 1.016 | 0.067 | 21, 25, 29 | 3.58 / 3.58 | 3.31 / 3.79 |
| 6 | Partial fractions | 972 | 0.0454 / 2.890 | 0.016 | 432, 648, 972 | 1.76 / 1.97 | 1.62 / 1.98 |
| 7 | Integration by partial fractions | 32 | 0.00402 / 3.351 | 0.0012 | 8, 16, 32 | 0.78 / 2.03 | 1.12 / 3.32 |
| 8 | Surd-square simplification | 6 | 0.000473 / 3.059 | 0.00015 | 4, 5, 6 | 2.27 / 4.67 | 2.25 / 4.93 |

Slopes are local log–log fits on the indicated matched sizes, not
asymptotic claims. The Swinnerton–Dyer fits use degree `2^k`. By excess
wall slope the order is univariate GCD, multivariate GCD, dense univariate
factor, then multivariate factor (effectively tied). The other wall
slopes are lower than Mathematica's. Of the rows with a steeper elapsed
slope, only the two GCD rows also have steeper instruction slopes.
The dense univariate factor size 900 and integral size 32 have only one
checked pair each; their wall fits are particularly sensitive to noise.
Swinnerton–Dyer size 8, multivariate factor size 33, multivariate GCD
sizes 33 and up, and larger partial-fraction rungs lack checked fresh
pairs under this measurement protocol. They carry no rank.

## Simplification panel

Shifted double angles do not enter the ranking: the returned values
agree where the source is defined, but Mathematica removes poles. The
fixed panel has no size axis. Its 130 rows used a four-second search
budget inside the five-second process watchdog. There were 36 completed
same-domain rows, 39 completed rows with no sampled domain difference,
31 with a witnessed source-domain difference, and 24 unverified. The
highest ratio was 0.154 among the same-domain rows and 0.620 among the
probe-only rows. Neither group showed a loss. The domain-changing
`c68b7dce` passes comparison is diagnostic only: Verin took 3.03 s and
Mathematica 0.124 s, but Mathematica returns zero at `caseVar0 = I`, where
the source is undefined. A profile of the Verin call spent most of its
time in the multivariate polynomial GCD invoked by rational cancellation.
It would be incorrect to recover that timing by dropping the poles.

## Follow-up in rank order

The univariate GCD first reused transform images across the half-GCD
matrix operations, then used exact native-field blocks above the
single-transform length limit. At 24,300 the two changes reduced the
count from 3.53B to 2.62B. The latest two checked reference pairs put the
ratio at 1.33; further comparison is still warranted. Multivariate GCD
is already ahead at every checked matched rung; its 36 and 40 process
caps on Verin were removed by a separate exact input-multiplication
change. The local slope at 20–30 is still steeper than Mathematica's.
The remaining families have no measured wall loss on the comparable
rungs. A change solely to improve a local slope needs a larger matched
panel or independent profile evidence, not an extrapolated crossover.
