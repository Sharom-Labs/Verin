# Exact columns for crowded polynomial recombination

The reduction keeps an exact inverse of the row operations so that it can
recover the original factor pairings. Each operation changes or swaps
columns of that inverse. Store those columns contiguously, and retain
only the coordinates that the factor-membership proof reads. A swap is
now a swap of column descriptors, not a walk over every row. When both
entries of a product fit in 64 bits, their product fits exactly in
128 bits; wider entries still use the original checked operation.
The floating-point choice of row operations and the exact exclusion and
division checks are unchanged.

## Five-second public pairs

Control `1ea67592`, candidate `dbde2626`. Five alternating fresh-process
pairs per size, with the result cache off and no warm-up. All 30 timed
calls completed. The table shows medians of the operation timings.

| Degree | Control → candidate (M instructions) | Control → candidate (s) |
|---:|---:|---:|
| 64 | 90 → 91 | 0.037 → 0.036 |
| 128 | 158 → 158 | 0.053 → 0.058 |
| 256 | 8,529 → 4,216 | 3.507 → 1.356 |

Dense univariate factoring controls at sizes 320 and 900 showed
essentially unchanged instruction counts (212M and 1.75B respectively).
At 900 the median paired wall ratio was 1.00 despite noisier medians of
the two standalone series. In an isolated exact polynomial driver, the
change also cut an irreducible and its translate from 4.32B to
2.11B instructions. This case recovers both planted factors, rather
than only proving that a single input is irreducible. The isolated
checks matched complete coefficient sequences in all four comparisons.

Capped exact-output comparisons matched the entire rendered factors at
all three degrees. The degree-256 control timed out on the first audit
attempt; the retry completed on both builds within the same cap.
