# Symbolic determinant scaling near one Mathematica second

The input at each size is a square matrix with a different scalar symbol in
every entry. The reference is Mathematica 15.0.0, `Det[m]` with the system
cache cleared before each call. The Verin baseline is `854b550b` in release
mode, with fresh workspaces and its result cache off. Matrix setup, result
traversal and answer checks are outside the timed regions. All timed calls
have a five-second cap. The largest rung is n=10, where `Det[m]` takes 1.46 s.

## The original comparison: Mathematica `Det`

Milliseconds and millions of retired instructions, median of three unless
noted. The counters are the more stable measure of scaling; elapsed time is
sensitive to load and to core placement.

| n | Mathematica ms | Main ms | Mathematica M instr. | Main M instr. | Mathematica depth |
| --: | --: | --: | --: | --: | --: |
| 5 | 5.480 | 1.126 | 14.876 | 2.463 | 3 |
| 6 | 16.479 | 17.172 | 51.644 | 31.049 | 5 |
| 7 | 52.310 | 2.081 | 148.761 | 8.205 | 7 |
| 8 | 132.439 | 26.164 | 393.606 | 59.630 | 9 |
| 9 | 359.025 | 251.122 | 1199.095 | 502.715 | 11 |
| 10 | 1463.479 | 2817.818 | 6175.437 | 5848.345 | 13 |

At n=10, main finished twice (2.673 s and 2.963 s); the third run was
`> 5 s (capped)`. Both n=10 medians use completed runs only. The process cap
also covers setup and teardown, so the capped run cannot be ordered by its
unobserved engine time. The n=10 main baseline was not rerun after the cap. The older implementation previously
reported as capped was not rerun either (`> 5 s (capped)`).

On 7–9, the log–log instruction slope is 16.34 for main vs 8.28 for
Mathematica; including the n=10 rung gives 18.29 vs 10.25. The latter wall
slopes using completed runs are 20.07 vs 9.18. These are local fits, not complexity exponents.
At n=10 main retires 0.95× Mathematica's instructions but takes about 2×
as long in the median of completed runs.

## Why the slopes are not directly comparable

The Verin determinant API promises an expanded polynomial. For independent
entries, each permutation has a distinct product, so there are exactly n!
terms. Merely counting those terms has a fitted slope of 18.39 on 7–10.
Mathematica's plain `Det` returns nested sums from n=6 onward: depth 3 is
compatible with a flat sum of products, but the depth increases to 13 by
n=10. Its n=10 result has 23,713,186 leaves (`LeafCount`), versus
41,731,201 for a flat sum of products with an explicit -1 on negative terms.
This is not a like-for-like test of explicit expansion.
