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

## Wide, non-shape lexicographic quotients

A shape-position attempt builds the exact multiplication table for the
last variable and its power columns. Failure to span the quotient does
not invalidate those columns. On the wide exact route, keep the power
columns and, when sparse enough, keep the multiplication table with one
common denominator. The lexicographic traversal sees a surviving
monomial's parent before the child. For multiplication by the last
variable, apply the table to the already available parent coordinates
instead of recursively expanding the graded rules for the child. A
missing parent or an expensive table product leaves the ordinary exact
reduction in place. Cached normal forms also keep their support so
adding a column without rescaling visits only nonzero coordinates.

The independent images used by FGLM, and its exact zero checks for a
new basis relation, are unchanged. The table comes from the same exact
source quotient: multiplying a cached parent image by the variable
therefore gives the same coordinates as an independent reduction.

Four interleaved calls per build compared `854b550b` to `8b876c1b`
with the same five-second cap. The full primitive integer bases matched
on every rung, including the unchanged-path controls below.

| Cyclic lex size | Wall seconds, main → candidate | Retired instructions (M), main → candidate |
| ---: | ---: | ---: |
| 4 | 0.000264 → 0.000273 | 1.14 → 1.19 |
| 5 | 0.00683 → 0.00685 | 27.7 → 25.2 |
| 6 | 0.93714 → 0.14649 | 2,564 → 456 |

At size 6, the stored Mathematica reference took 1.704 s and 7,444 M
instructions. On sizes 4–6, wall and instruction slopes fell from
19.96 and 18.85 to **15.47 and 14.63**, below the reference's
17.44 and 17.17. Reusing just the power columns and the supported
coordinates, without the multiplication table, retired 2,234 M
instructions at size 6 and still had an instruction slope of 18.39.

| Control and fit sizes | Anchor | Wall seconds, main → candidate / Mathematica | Wall slopes, main → candidate / Mathematica | Instruction slopes, main → candidate / Mathematica |
| --- | ---: | ---: | ---: | ---: |
| Cyclic graded, 4–6 | 6 | 0.085 → 0.081 / 0.139 | 15.02 → 14.99 / 14.94 | 14.44 → 14.34 / 15.38 |
| Katsura graded, 5–7 | 7 | 1.510 → 1.471 / 1.979 | 12.11 → 12.20 / 12.33 | 12.53 → 12.51 / 13.13 |
| Katsura lex, 4–6 | 6 | 0.422 → 0.431 / 1.182 | 11.28 → 11.19 / 11.33 | 11.42 → 11.34 / 11.51 |

The graded cyclic elapsed slopes are effectively tied: selecting one
observed sample per rung gives candidate slopes of 14.35–15.17, which
bracket the reference's 14.94. Its instruction slope and measured anchor
both favor the candidate. The same sample sensitivity check on cyclic
lex gives 13.92–16.05, entirely below the reference's 17.44. These ranges
are not confidence intervals. The Katsura lex reference is from the
[checked capped comparison](2026-12-21-lexicographic-order-conversion.md).

An inline-coefficient prototype for exact graded certificates retired
4.6% more instructions at Katsura 7 and was reverted. The size-8
background prototype was **> 5 s (capped)**; the older control and
Mathematica were already known to be beyond the cap and were not rerun.
That rung is not used for a slope or a current wall-time comparison.

## Cyclic lexicographic slope on sizes 5 and 6

On a wide finite quotient where general exact FGLM is available, one
singular prime image can skip the expensive exact shape-position attempt.
This is a routing decision, not a rank certificate over the rationals.
General FGLM reuses the exact sparse multiplication table, builds its own
rational pivots, and still certifies the resulting relations and quotient
dimension. A nonsingular image or a denominator that cannot specialize
leaves the original route in place.

Four alternating cold release processes per build ran at normal priority,
with the result cache disabled and a five-second cap each. Both builds
returned identical full exact bases. The two-point log–log slope uses
sizes 5 and 6 only; the Mathematica 15.0.0 reference is from the
[earlier checked comparison](2026-12-21-shape-position-solving.md).

| Cyclic lex | Control wall | Candidate wall | Control instructions | Candidate instructions |
| --- | ---: | ---: | ---: | ---: |
| 5 | 1.941 ms | 1.956 ms | 24.59 M | 24.60 M |
| 6 | 30.954 ms | 23.997 ms | 463.69 M | 356.44 M |
| Slope 5–6 | 15.19 | **13.75** | 16.11 | **14.66** |
| Mathematica slope 5–6 | 15.1 | — | 16.3 | — |

The size-6 call retired 23.1% fewer instructions. The graded-order controls
also returned identical bases, with median instruction changes below 0.4%
at both sizes. Neither the two-point slopes nor the threshold extrapolate
to larger systems or other monomial orders.
