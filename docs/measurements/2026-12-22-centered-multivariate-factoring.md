# Centering dense multivariate factorizations

When the partial-derivative checks show that a polynomial depends on a
single integral linear coordinate `t = x0 + sum(wi*xi)`, factoring works
on a univariate restriction. A hidden offset in that coordinate can turn
a sparse polynomial into a dense one with large coefficients. This
raises the cost of modular factor recombination and Hensel lifting even
when the multivariate factors are cheap to produce.

For degree at least 16, derive the integral displacement that removes
the coefficient below the leading term. Try a bounded Taylor shift and
keep it only when the sum of coefficient bit lengths at least halves.
We require a displacement realizable by an integer specialization of
one of the other variables. Factor and check the centered restriction;
undo the shift on the exact factors and substitute the proven linear
coordinate. An integer translation preserves content, multiplicities
and irreducibility. At the recorded specialization the returned factor
reduces to precisely the univariate polynomial for which the evidence
was found, so that evidence is not attached to a different polynomial.
Nonintegral or unhelpful shifts and inputs without the coordinate proof
retain the previous behavior.

## Measurement

The paired workload constructs the expanded product of
`(1+x+y+z)^n+1` and `(1+x+y+z)^n+2`, as in `factor_multivariate` in
`just/mathematica_sweeps.py`. The polynomial API comparison builds both
revisions with the same release flags, alternates order and uses a fresh
process per observation. A five-second watchdog includes construction,
factoring, product verification and serialization; the timings and
instruction counts only cover factoring. The untimed exact audit checks
the reconstructed product and compares every factor coefficient, term
order, content and multiplicity across binaries. Unshifted and
non-unit-weight coordinates are controls.

| Native case | Old (M instructions) | Centered (M instructions) |
|---|---:|---:|
| Shifted, size 10 | 3.37 | 3.16 |
| Shifted, size 12 | 4.65 | 4.65 |
| Shifted, size 14 | 22.46 | 5.56 |
| Shifted, size 29 | 41.77 | 38.23 |
| Shifted, size 33 | 62.34 | 59.35 |
| Shifted, weighted, size 14 | 36.62 | 9.81 |
| Unshifted control, size 14 | 3.21 | 3.27 |

These medians are from three alternating pairs. The matched native
instruction slope on 10, 12, 14 changed from 5.52 to 1.69; the stored
Mathematica 15.0.0 slope was 2.75. The native old slope is not the
previously reported expression-level 4.16, because these counters
exclude the conversion into a polynomial and back. At size 14 the
median native factor call fell from 1.61 ms to 0.49 ms. Across all 45
pairs the two builds returned identical exact factors and both product
checks passed; no call reached five seconds.

## Expression-level sweep

The release `sweep` example measured the same requests as the stored
`factor_multivariate` sweep. The historic control is `b4fff6c9`; the
candidate is `9a7c743b`, based on `bf77a085`. The native pairs above
isolate the centering change on the candidate's base, whereas the
expression sweep compares against the revision used for the prior
reference refresh. Each row is the median of three fresh processes per
build in alternating order, with caching disabled and a five-second
watchdog including setup. Separate exact-output calls used the same cap.

| Size | Old → centered (M instructions) | Old → centered (ms) |
|---|---:|---:|
| 10 | 9.22 → 9.06 | 4.54 → 4.50 |
| 12 | 14.03 → 14.00 | 6.77 → 5.16 |
| 14 | 37.37 → 20.96 | 13.19 → 7.65 |
| 21 | 66.60 → 63.02 | 22.99 → 18.65 |
| 25 | 116.72 → 112.51 | 26.56 → 36.24 |
| 29 | 191.43 → 188.11 | 47.05 → 43.48 |
| 33 | 250.52 → 246.15 | 66.45 → 84.35 |

The expression-level instruction fit on 10, 12 and 14 fell from 4.10 to
2.49, against 2.75 for the stored Mathematica 15.0.0 points. The fit is
local; instructions still grow steeply at larger sizes, where input and
output conversion dominate. Wall medians at 25 and 33 rose despite
lower instruction counts, so the gains are not uniform across metrics.
All 54 timed calls completed within the cap. Full printed factors
matched at all nine sizes, including the controls 6 and 8.

### Wall-time controls at sizes 25 and 33

The first three expression-level pairs showed lower instruction counts but
higher individual wall-time medians at sizes 25 and 33. In a repeat,
16 alternating old/centered pairs per size used the same release binaries
(`b4fff6c9` and `9a7c743b`), a fresh process for each call, the disk cache
off, and a five-second process watchdog. Each set included four old/old
and four centered/centered controls, interleaved with the cross-build
pairs. All 48 pairs completed. These are medians of within-pair ratios;
control ranges pool both same-build controls and give second/first ratios.

| Size | Wall, centered/old | Same-build wall range | Instructions, centered/old | Whole-process cycles, centered/old |
|---:|---:|---:|---:|---:|
| 25 | 0.985 | 0.471–1.142 | 0.977 | 1.004 |
| 33 | 1.048 | 0.644–1.657 | 0.981 | 0.993 |

The size-25 slowdown did not recur. The 4.8% size-33 difference is small
relative to the variation on identical binaries and was not accompanied
by higher whole-process cycles. Peak physical footprint differed by a
median of 136 KiB at size 25 and 48 KiB at size 33; median page-fault
counts did not increase. Process totals include input construction and
are not a direct measurement of cache or DRAM traffic.

To isolate the factoring operation, eight more alternating pairs per size
used same-base release polynomial drivers (before and after centering,
without the expression bridge). Both drivers checked the exact factor
product and the paired results matched coefficient for coefficient. The
centering-to-old ratios below are again medians of within-pair ratios.
The allocation counters exclude input construction and checking.

| Size | Factor wall | Factor cycles | Allocated bytes | Peak live-byte growth |
|---:|---:|---:|---:|---:|
| 25 | 0.953 | 0.945 | 0.999 | 1.001 |
| 33 | 0.793 | 0.948 | 0.979 | 1.001 |

The repeated expression-level observation is consistent with wall-time
noise, not with a persistent regression in the centering kernel. The
isolated factor call used fewer instructions and cycles at both sizes,
with roughly unchanged peak live memory. There is no evidence here for a
factor-path change to recover the original wall-time medians.
