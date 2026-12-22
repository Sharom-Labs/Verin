# Exact Gröbner speed follow-up

## Sparse polynomial graphs

In plane-curve elimination, the image of a monomial is a shifted product
of powers of the two coordinate polynomials. For wide graphs with sparse
coordinates, form each cached product from a preceding product and one
sparse coordinate, rather than convolving two separately computed dense
powers. In the prime image, at most four products of residues below
$2^{31}$ fit in one unsigned word; reduce once after accumulating them.
The lex traversal visits a predecessor before its multiple, and if an
earlier leading monomial pruned the predecessor it also prunes the
multiple.

Digit lifting uses the same idea for exact columns. The product of the
powered absolute coefficient sums bounds every partial sum, including as
signed terms cancel. If that bound cannot guarantee a signed-word result,
the existing integer-polynomial calculation takes over. The stricter
per-column bound for digit corrections and the exact relation checks are
unchanged. Small or dense graphs keep the existing product calculation.

## Curve results

Four alternating release calls on each side, with the same prebuilt
inputs, compared `854b550b` to `5d4af79f`. Every completed call was
bounded by a five-second process deadline. The full primitive integer
bases matched at all seven sizes; counters subtract the read floor.
Mathematica 15.0.0 numbers are stored observations from the
[previous comparison](2026-12-21-limits-bases-solving-scaling.md),
which also independently checked the reduced bases.

| Degree | Wall seconds, main → candidate | Retired instructions (M), main → candidate | Stored Mathematica, seconds |
| ---: | ---: | ---: | ---: |
| 6 | 0.00272 → 0.00326 | 11.2 → 11.2 | — |
| 8 | 0.02733 → 0.02171 | 108 → 108 | — |
| 10 | 0.06012 → 0.03730 | 218 → 100 | 0.129 |
| 12 | 0.42418 → 0.15199 | 1,573 → 638 | 0.470 |
| 13 | 0.10386 → 0.02930 | 558 → 98 | 0.194 |
| 14 | 0.95513 → 0.62912 | 5,410 → 3,035 | 1.802 |
| 15 | 0.40669 → 0.07713 | 1,312 → 282 | 0.750 |

The near-one-second anchor is degree 15. The candidate retired 282 M
instructions there against Mathematica's 2,157 M; at degree 14 it retired
3,035 M against 6,925 M. The local slopes on degrees 13–15 were
9.79 → 7.19 for wall time and 6.29 → 7.85 for instructions, against
Mathematica's 9.70 and 7.98. Both engines peak at degree 14 within this
window. These slopes summarize the measured rungs, not a power law;
the higher candidate instruction slope reflects retiring fewer
instructions on every rung, but with unequal gains.
