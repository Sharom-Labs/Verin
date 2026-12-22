# Reusing polynomial matrix transform images

Half-GCD applies a polynomial matrix to a vector and composes two
polynomial matrices. Each output is a sum of two products. For sufficiently
large, comparably sized entries in the native transform field, transform
each input once, sum the two products pointwise, then invert once per
output. This reduces the transforms from 12 to 8 for a vector and
from 24 to 12 for a matrix. Padding covers the full length of every
linear convolution; truncation and coefficient normalization follow the
inverse transform. Other sizes and fields use the previous products.

## Capped paired public GCD runs

Control `606411b2`, candidate `331811a4`. Three alternating fresh-process
pairs per size, cache off, no warm-up, and a five-second process watchdog.
The table shows operation medians; it excludes expansion and printing.

| Size | Control → candidate (M instructions) | Control → candidate (s) |
|---:|---:|---:|
| 9,600 | 614 → 611 | 0.231 → 0.266 |
| 12,800 | 995 → 992 | 0.437 → 0.433 |
| 16,000 | 1,455 → 1,450 | 0.509 → 0.585 |
| 24,300 | 3,531 → 3,085 | 1.278 → 1.212 |
| 30,000 | 3/3 capped on each build | — |

The three smaller controls use the same packed dispatch. Their counts
are within 0.5%; their wall times vary across trials. At 24,300 all
timed processes finished and the instruction count fell 12.6%. The
wall difference is smaller than the spread across trials. This reduces
but does not close the Mathematica gap at that size.

Separate five-second full-output invocations finished at all five sizes,
including 30,000, and matched the complete printed GCD on each build.
The independent polynomial regression compares the exact divisor and
both cofactors for signed inputs of equal and unequal degrees and a
prime image with an extra common factor.
