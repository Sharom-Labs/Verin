# Wide exact Taylor remainder limits

A Taylor remainder limit was expanding and memoizing each monomial of
its subtracted polynomial, sometimes twice when the quotient needed more
precision. At zero, wide sums now read literal rational monomials in the
local coordinate. The left-hand coordinate changes the sign of odd
powers; guarded and other terms still use the ordinary expansion.
Multiplying a long jet by a signed unit monomial now copies or negates
its known coefficients instead of doing a one-term Cauchy sum at each
order. The same product remainder calculation still applies.

The release comparison uses the split without and with these series
changes, one worker, the operation cache off, and interleaved A/B/B/A
legs (19 warmed calls per leg for the large cases, 41 for small).
Instruction medians subtract the harness floor. Exact results and
cutoffs agree across all legs. Independently, both binaries returned
`1/n!` or the exact binomial coefficient for all six remainder requests.

| Exact request | Verin ms, before → after | Verin instructions, before → after | Stored Mathematica ms |
|---|---:|---:|---:|
| Square-root remainder, n=31 | 0.783 → 0.323 | 1.80 M → 1.77 M | 334.9 |
| Exponential remainder, n=31 | 0.873 → 0.356 | 2.12 M → 2.11 M | 701.7 |
| Square-root remainder, n=162 | 4.670 → 0.803 | 28.01 M → 5.16 M | — |
| Exponential remainder, n=162 | 3.802 → 0.626 | 22.43 M → 4.63 M | — |
| Square-root remainder, n=486 | 45.83 → 2.51 | 186.03 M → 17.18 M | — |
| Exponential remainder, n=486 | 25.48 → 2.62 | 151.03 M → 19.90 M | — |
| Log quotient, order 40 | 0.557 → 0.545 | 2.68 M → 2.67 M | 0.812 |
| Log quotient, order 640 | 19.75 → 12.51 | 85.91 M → 86.00 M | 92.29 |
| Tangent, order 320 | 11.66 → 11.11 | 85.87 M → 84.71 M | 223.89 |

The remainder anchors come from the
[checked sized-limit runs](2026-12-21-limits-bases-solving-scaling.md);
the series anchors come from [the sweep data](../../benchmarks/mathematica/sweeps.json).
Mathematica did not finish the size-32 remainder inputs under that run's
cap, so there is no measured cross-engine speedup at sizes 162 or 486.
At order 486 Verin uses 90.8% fewer instructions on the binomial limit
and 86.8% fewer on the exponential limit. The other control measurements
are roughly flat in instructions; their wall changes are not evidence
of an optimization. The order-640 logarithm quotient still spends most
samples reducing output fractions.
