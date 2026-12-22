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

## After the first round of improvements

The largest newly checked univariate GCD size is 24,900. The exact
balanced-transform implementation and its retuned crossover returned
0.710 s versus 0.672 s there (1.06×; three checked pairs). The preceding
16,000 and 24,300 points were 0.98× and 0.89×, with five checked pairs
each. Fitting these three matched sizes gives wall slopes of 1.09 and
1.10 (Verin / Mathematica), and instruction slopes of 1.00 and 1.13.
The upper-size elapsed results are mixed, not a demonstrated wall lead
for either engine.

Shorter univariate GCDs are the clearest remaining wall deficit in this
panel. At 9,600, four exact pairs gave 0.272 s vs 0.175 s (1.56×), even
though Verin retired 610M versus Mathematica's 791M instructions. The
original 9,600 instruction regression against Verin's own earlier
release remains fixed. Only one fresh 12,800 pair completed with the
full check (0.441 s vs 0.316 s). An earlier cutoff recovered time at that
size but added about 10% instructions at 13,200, so the final cutoff
kept the packed path there. Repacking the small-prime image into 16-bit
storage increased instructions by 27–30% in six coefficient-exact
polynomial API comparisons and was not retained.

The checked frontier also moved from size 29 to 33 for multivariate
factor (0.086 s vs 1.305 s, two pairs), and from 972 to 1,152 for
partial fractions (0.129 s vs 2.435 s, two pairs). Three checked dense
factor pairs at 900 gave 0.316 s vs 2.729 s. These timings confirm the
wall lead at the extended factoring and partial-fraction rungs; they
are not precise enough to establish a new slope from the old panels.
The multivariate GCD still has no checked Mathematica pair at 36, where
the separate Verin expansion optimization completes and verifies all
coefficients. No domain-changing simplification has been promoted into
this comparison.

For crowded univariate factorization, the last checked degree-256
reference pair before the change was 2.120 s vs 4.340 s; there was only
one completed pair. A separate capped comparison of the two Verin
builds cut the degree-256 instruction count from 8.53B to 4.22B and the
wall median from 3.51 s to 1.36 s, with exact full outputs. The fresh
Mathematica retries after the change checked both lower degrees (64 and
128) but were censored at 256, so they do not provide a new matched
upper slope or ratio for that family.
