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

## After narrow, wide, and fused-transform GCD

The final univariate GCD panel uses the [narrow crossover](2026-12-22-narrow-gcd-crossover.md),
[wide transform reconstruction](2026-12-22-wide-transform-gcd.md), and
[fused four-point base](2026-12-22-four-point-transform-base.md) together.
Each successful pair passed an independent full coefficient comparison;
no timeouts or suspensions are used as timings. The largest-rung ranks
below use ratios of engine medians. The slopes fit log wall and log
instruction counts against log size, using only the listed shared rungs.

| Rank | Family | Largest matched size (pairs) | Verin / Mathematica (s) | Ratio | Fit sizes | Wall slopes, V / M | Instruction slopes, V / M |
|---:|---|---:|---:|---:|---|---:|---:|
| 1 | Univariate GCD | 40,000 (10) | 1.221 / 1.201 | 1.017 | 30,000, 32,700, 40,000 | 1.67 / 1.08 | 1.73 / 1.09 |
| 2 | Dense univariate factor | 900 (3) | 0.316 / 2.729 | 0.116 | 480, 720, 900 | 1.25 / 1.55 | 2.05 / 2.33 |
| 3 | Swinnerton–Dyer factor | 7 (3) | 0.0397 / 0.480 | 0.083 | 5, 6, 7 (pre-change) | 1.80 / 3.35 | 1.71 / 3.10 |
| 4 | Multivariate factor | 33 (2) | 0.0863 / 1.305 | 0.066 | 25, 29, 33 | 3.11 / 2.97 | 2.91 / 4.70 |
| 5 | Multivariate GCD | 36 (1) | 0.264 / 4.280 | 0.062 | 30, 33, 36 | 3.79 / 5.04 | 3.45 / 4.33 |
| 6 | Partial fractions | 1,296 (1) | 0.0689 / 3.628 | 0.019 | 972, 1,152, 1,296 | 1.78 / 0.66 | 1.75 / 2.00 |
| 7 | Integration by partial fractions | 32 (1) | 0.00402 / 3.351 | 0.0012 | 8, 16, 32 | 0.78 / 2.03 | 1.12 / 3.32 |
| 8 | Surd-square simplification | 6 (2) | 0.000473 / 3.059 | 0.00015 | 4, 5, 6 | 2.27 / 4.67 | 2.25 / 4.93 |

By excess wall slope the order is partial fractions (+1.12), univariate
GCD (+0.60), and multivariate factor (+0.14).
The partial-fraction and multivariate-factor slopes are not supported by
an instruction-slope loss, and the partial-fraction fit includes one
upper sample and visibly noisy middle timings. Both families still have
large wall leads. The crowded-factor fit uses degree `2^k` and keeps the
pre-change points separate from the post-change ratio; the post-change
reference at degree 256 did not complete and cannot extend that fit.

No new comparable loss emerged in the simplification panel. The fixed
panel still has no meaningful size slope, and source-domain changes
still cannot be counted as performance wins.

### Univariate GCD within the matched range

| Size | Exact pairs | Verin / Mathematica (s) | Median paired wall ratio | Verin / Mathematica (M instructions) |
|---:|---:|---:|---:|---:|
| 9,600 | 4 | 0.177 / 0.211 | 0.839 | 406 / 790 |
| 12,800 | 4 | 0.269 / 0.322 | 0.859 | 622 / 1,083 |
| 15,200 | 12 | 0.331 / 0.316 | 1.042 | 870 / 1,301 |
| 17,600 | 2 | 0.384 / 0.821 | 0.538 | 1,071 / 1,526 |
| 19,200 | 5 | 0.550 / 0.552 | 1.022 | 1,411 / 1,677 |
| 24,900 | 5 | 0.577 / 0.718 | 0.803 | 1,438 / 2,258 |
| 30,000 | 5 | 0.792 / 0.904 | 0.890 | 1,929 / 2,777 |
| 32,700 | 5 | 0.744 / 0.889 | 0.872 | 2,088 / 3,060 |
| 40,000 | 10 | 1.221 / 1.201 | 1.030 | 3,121 / 3,798 |

The initial 15,200 panel gave a median paired ratio of 1.43; seven new
pairs gave 1.02, with individual ratios from 0.64 to 1.16 and essentially
unchanged instructions. Neither lazier narrow row reduction nor recovery
of both cofactors in the larger transform field paid for itself in
exact paired trials. At 40,000 the per-engine instructions and the local
slopes suggest a transform-size cost even though the measured elapsed
loss is small. The comparison does not establish a speed ratio beyond the
largest checked common size.

### Multivariate GCD after input expansion was fixed

At 33 and 36, separate Mathematica input setup was the repeated
failure. Expanding the two powers of `1+x+y+z` once, then taking the
same linear combinations, constructs exactly the same expanded inputs
as multiplying the original expressions. This setup is outside the
operation timer. The new method produced two complete coefficient-exact
pairs at 33 and one at 36, where both complete output polynomials
matched the same planted divisor. The size-40 reference did not give a
checked pair; the Verin operation did complete.

The earlier 20–30 multivariate wall-slope loss did not persist in the
30–36 fit. One reference pair at 36 is enough to establish successful
comparison and a large elapsed lead on that call, not a precise slope.

### Upper-size result after sharing split-transform spectra

[Sharing the short spectrum](2026-12-22-shared-split-transform-prefix.md)
cut the public instruction count by a further 1–3% at 30,000 and 40,000
without a repeatable Verin-versus-Verin wall effect. Four fresh checked
Mathematica pairs at 40,000 nevertheless measured 1.275 s versus
1.027 s (1.24× by engine medians; 1.21× by paired median), and 3.075B
versus 3.807B instructions. One other pair was suspended. The matching
30,000 and 32,700 reference retries failed at kernel startup; this
panel does not supply a post-change slope. The widest univariate GCD
remains the first target; the separate 15,200 repeat did not show a
comparable stable gap.

### After multi-block native convolution

[Multi-block native convolution](2026-12-22-multi-block-native-gcd.md)
removes the observed upper-size GCD deficit. Seven checked pairs at
40,000 give a median paired wall ratio of 0.844, down from 1.21 in the
previous split-spectrum panel. Three checked pairs at 48,000 extend
the matching frontier and give 0.712. At 30,000, 32,700, 34,000,
40,000 and 48,000 the fitted slopes are 0.13 versus 0.45 for wall and
0.89 versus 1.09 for instructions. The wall fit is especially noisy:
there are only three pairs at 48,000, and the wall median at 48,000 is
below that at 40,000 even though both instruction counts rise. This
fit describes the checked panel, not an asymptotic scaling law.

| Size | Exact pairs | Verin / Mathematica (s) | Median paired wall ratio | Verin / Mathematica (M instructions) |
|---:|---:|---:|---:|---:|
| 15,200 | 4 | 0.350 / 0.352 | 1.041 | 878 / 1,302 |
| 19,200 | 4 | 0.562 / 0.514 | 1.083 | 1,410 / 1,679 |
| 30,000 | 5 | 0.751 / 0.889 | 0.841 | 1,908 / 2,785 |
| 32,700 | 5 | 0.786 / 0.984 | 0.817 | 2,058 / 3,049 |
| 34,000 | 5 | 0.898 / 1.019 | 0.881 | 2,343 / 3,179 |
| 40,000 | 7 | 0.988 / 1.180 | 0.844 | 2,535 / 3,790 |
| 48,000 | 3 | 0.776 / 1.092 | 0.712 | 2,938 / 4,648 |

The highest observed ratio is now the interior GCD rung at 19,200.
The partial-fraction wall-slope warning did not get stronger evidence:
a retry gave 0.028 / 2.739 s at 972 and 0.036 / 4.231 s at 1,296,
with one exact pair each, but all five middle-size reference timings
were suspended. These points do not replace the existing fit.

### After centered short division

[Centered short division](2026-12-22-balanced-short-gcd-division.md)
cut public instructions by 6% at 19,200 and 10% at 24,900, without
materially changing the 9,600 and 15,200 controls. The median paired
wall ratio at 19,200 fell from 1.083 to 0.958 in fresh, exact pairs.

| Size | Exact pairs | Verin / Mathematica (s) | Median paired wall ratio | Verin / Mathematica (M instructions) |
|---:|---:|---:|---:|---:|
| 15,200 | 3 | 0.403 / 0.391 | 1.029 | 866 / 1,298 |
| 19,200 | 3 | 0.547 / 0.573 | 0.958 | 1,323 / 1,681 |
| 40,000 | 4 | 0.985 / 1.239 | 0.787 | 2,340 / 3,808 |
| 48,000 | 5 | 1.117 / 1.549 | 0.754 | 2,655 / 4,646 |

The latest four-rung fit uses the points in this table: wall slopes
0.86 versus 1.16 and instruction slopes 0.92 versus 1.11. At 40,000,
three separate candidate/reference pairs had pointed in both directions
(paired median 1.17). Reference times were 0.642–0.806 s in those pairs,
despite nearly unchanged reference counts (about 3.81B instructions).
The table uses a tighter follow-up: the pre-division build and centered
build bracketed the same Mathematica call, with the order alternated,
all under the five-second cap. Four of eight triples checked every
coefficient on all three sides. The within-triple median ratios to the
reference were 0.846 before and 0.787 after; the centered/control wall
ratio was 0.966. The large swing in wall time is not a corresponding
change in instruction count. Suspended or startup-failed triples do
not enter the fit.

A further experiment sharing operand block spectra across wide matrix
rows saved about 4% and 6% isolated polynomial instructions at 40,000
and 48,000, respectively, with all exact coefficients matching. It was
not needed to resolve the measured wall deficit, and this isolated
result does not establish a public elapsed gain.

The closest remaining measurement is 15,200: the latest paired ratio
of 1.029 is not distinguishable from prior repeat variability. The
[ranked summary](../design/mathematica-comparison.md#size-scaling-and-the-one-second-comparison)
keeps the partial-fraction and multivariate-factor slope signals visible
without treating extrapolations or censored reference calls as losses.
