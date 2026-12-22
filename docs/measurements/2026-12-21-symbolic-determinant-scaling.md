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
## Emit ordered supports, not a sort of all matchings

The baseline already streams perfect matchings for square-free unit products.
Its traversal order does not always match the structural order of the factors:
for example, the two-digit labels at n=10 sort before some single-digit ones.
The new traversal detects disjoint structural rank ranges by row or by column.
It visits the ranges most-significant first, then the entries in rank order;
permutation parity accounts for reordering rows, and transposing preserves the
determinant. A table of viable transitions precomputes the combined entry and
permutation signs and counts the terms in each sign group. This also works for
sparse signed matrices and entries with multiple factors when the existing
square-free, distinct-support proof applies. Interleaved ranges still use a
comparison sort, and other coefficient domains keep their existing paths.

The candidate (`5a767f0b`) used the same timed operation and release profile.

| n | Expanded products | Candidate ms | Candidate M instr. |
| --: | --: | --: | --: |
| 7 | 5,040 | 1.530 | 8.027 |
| 8 | 40,320 | 18.184 | 57.575 |
| 9 | 362,880 | 172.944 | 474.046 |
| 10 | 3,628,800 | 1973.974 | 4746.682 |

At n=10 the candidate finished in 1.881 s and 2.067 s; the third run was
`> 5 s (capped)`. As above, wall time and instructions
use only completed runs. The candidate retires 18.8% fewer instructions and
its elapsed-time median drops by 29.9%; it still takes longer than plain
Mathematica `Det`. The local candidate instruction slope is 16.20 over 7–9
and 17.81 over 7–10. The factorial term count itself fits slopes 16.99 and
18.39 over those respective windows. Avoiding the sort makes the expansion
cheaper, but cannot remove that output-size cost. A structural (unexpanded)
result would be a different contract, not an optimization of the same output.

In a separate allocation-instrumented run, n=10 returned all 3,628,800
terms and incurred 3,629,427 allocations and 1.20 GB of peak live heap.
This is a diagnostic run, not a timing comparison. At n=8 and n=9 the
expanded output also matched an independent rational determinant after
exact substitution.
