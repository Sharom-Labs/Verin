# Centering dense multivariate factorizations

When the partial-derivative checks show that a polynomial depends on a
single integral linear coordinate `t = x0 + sum(wi*xi)`, factoring works
on a univariate restriction. A translation of that restriction can
otherwise turn a sparse polynomial in an affine coordinate into a dense
polynomial with large coefficients. This raises the cost of modular
factor recombination and Hensel lifting even when the multivariate
factors are themselves cheap to produce.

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
