# Exact numeric complex inverse

A matrix over the Gaussian rationals needs no sparse polynomial terms.
Clear the row denominators directly into Gaussian integers, perform
fraction-free Gauss–Jordan on those scalars, then write each result with
the shared final pivot as denominator. Exact pivoting decides singularity;
there are no generator relations or input domains to check in this path.

Three alternating before/after rounds, twelve warm samples per engine per
round, compared all four `TimeInvGE` cases against Mathematica 15. The
result cache was off, the benchmark used one thread, and Verin instruction
counts subtract the empty harness. The table gives medians of the round
medians. All answers matched Mathematica on every round.

| Case | Before instructions | After instructions | Mathematica instructions | Before µs | After µs | Mathematica µs |
|:-----|--------------------:|-------------------:|-------------------------:|----------:|---------:|---------------:|
| A | 909,116 | 908,815 | 1,785,577 | 60.2 | 60.5 | 135.0 |
| B | 938,153 | 937,511 | 1,847,151 | 62.0 | 61.6 | 137.0 |
| C | 403,399 | 302,870 | 269,863 | 27.0 | 21.0 | 28.0 |
| D | 3,180,022 | 3,175,296 | 2,265,586 | 222.4 | 233.3 | 170.0 |

C retired 24.9% fewer instructions; it still retires 1.122× Mathematica's
instructions but takes 0.751× its wall time. A, B and D are symbolic
controls and their instruction counts changed by less than 0.2%.

## Cartesian entries and unit pivots

Recognizing a rational Cartesian scalar before expanding its sum or product
avoids intermediate sparse maps. The numeric elimination also skips
multiplication and exact division by a unit pivot. Three alternating
comparison rounds with 12 samples per side per round matched Mathematica
exactly on inverse A–D. Relative to `d93477d5`, inverse C went from
302,902 to 270,820 instructions, and from 21.29 to 18.63 µs. Mathematica
used 269,976 instructions and 28.00 µs. The remaining instruction
difference is +0.31%; the A, B and D instruction controls changed by less
than 0.5%.

Traversing the numeric pivot and destination row tails as slices removes
per-entry indexing and repeated tests on the same pivots. A fresh A/B with
the same three-round protocol measured inverse C at 270,877 → 269,375
instructions (Mathematica: 270,085) and 18.67 → 18.69 µs (Mathematica:
25.00 µs). This is instruction parity within the run-to-run spread, not
strong evidence of an instruction lead. All inverse answers remained exact.
