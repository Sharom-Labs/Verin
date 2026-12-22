# A checked narrow prime image for dense GCD

Large, low-height integer polynomials on the packed GCD path can try
127 before 8191. With balanced residues modulo 127, a fused Euclidean
row entry has magnitude at most `2 * 63^2 + 63 = 8001`. It fits in an
`i16` lane throughout the multiply, add, and fold; narrower storage alone
would still need widening before arithmetic modulo 8191. The transform
crossover is unchanged.

The prime must preserve both input degrees. Its image degree then bounds
the degree of the exact GCD from above. An image of degree zero proves
coprimality; a nonconstant lift still needs exact cofactors whose products
reconstruct both inputs. If either leading coefficient vanishes in the
narrow field or the lift fails, the previous path is tried. The narrow
image alone is never evidence for a nonconstant divisor.

The leading coefficient of the positive primitive divisor divides the
GCD of the two input leading coefficients. Scaling a monic image by that
whole GCD can wrap small coefficients when the two cofactors share a
large leading factor. Instead the narrow path tests possible positive
leads in the balanced range, selects the one with the smallest maximum
absolute coefficient, and sends that candidate through the same exact
cofactor checks. This is a search order, not a bound on the true
coefficients. A test covers both this wrap and an unlucky narrow prime
that gives two distinct exact cofactors the same image.

## Isolated polynomial API comparison

Capped release calls compared the full divisor and both cofactors on each
side; all six triples also matched the independently planted polynomials.
At size 8,200, taking the whole leading-coefficient GCD instead of choosing
a scale increased instructions from 337M to 517M, including the retry.
The checked scale selection removed that miss in the rerun.

| Size | Balanced 8191 → checked 127 (M instructions) |
|---:|---:|
| 6,400 | 214 → 137 |
| 8,200 | 337 → 208 |
| 9,600 | 455 → 282 |
| 11,200 | 607 → 371 |
| 12,800 | 765 → 457 |
| 13,600 | 859 → 508 |

## Five-second public comparison

Both release binaries use fresh processes at benchmark priority with the
cache off and no warm-up. Five pairs per size alternate the order of the
runs. The control uses balanced rows only (`47653b69`); the candidate
adds the checked 127 image (`dc5bdbfd`). Operation times exclude input
construction, printing and checking. Each process was capped at five
seconds.

| Size | Control → narrow (M instructions) | Control → narrow (ms) |
|---:|---:|---:|
| 1,600 | 37.1 → 30.7 | 17.0 → 12.7 |
| 3,200 | 98.1 → 77.2 | 41.0 → 28.0 |
| 6,400 | 307.1 → 230.3 | 135.5 → 95.7 |
| 8,200 | 439.8 → 308.1 | 170.1 → 132.6 |
| 9,600 | 575.5 → 401.8 | 244.1 → 175.6 |
| 11,200 | 748.3 → 510.2 | 334.9 → 225.2 |
| 12,800 | 931.0 → 623.5 | 402.8 → 291.7 |
| 13,200 | 1,036.7 → 698.3 | 431.4 → 234.2 |
| 13,600 | 1,034.6 → 683.5 | 268.3 → 222.1 |
| 16,000 | 1,165.2 → 1,169.3 | 427.7 → 399.3 |
| 24,300 | 1,750.7 → 1,756.7 | 664.0 → 714.5 |

All 110 processes completed within the cap. Separate capped runs checked
all eleven complete printed divisors against the control.

At 9,600 the additional image cut public instructions by 30% and the
paired build medians by 28%. The transform remains selected at 16,000
and 24,300, where instruction counts were within 0.4% and wall medians
moved in opposite directions. These are build-to-build comparisons,
not cross-engine wall ratios.

## Matched reference checks

Fresh interleaved calls used Mathematica 15.0.0 and compared every
coefficient with the planted divisor, up to a unit. The 9,600 and 12,800
sets have five attempts each. The 13,600 rung had twelve attempts over
two sessions; no censored result enters the medians. The rightmost column
is the median of the individual paired ratios, not the ratio of the two
wall medians.

| Size | Checked pairs | Verin / Mathematica wall medians (s) | Median paired ratio |
|---:|---:|---:|---:|
| 9,600 | 3 | 0.193 / 0.240 | 0.825 |
| 12,800 | 3 | 0.300 / 0.353 | 0.927 |
| 13,600 | 8 | 0.282 / 0.267 | 0.966 |

The former 9,600 deficit did not recur. At 13,600 the two ways of
summarizing the samples straddle parity, so the measurement does not
show a consistent wall winner at that boundary.
