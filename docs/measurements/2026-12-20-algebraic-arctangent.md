# Arctangent near a reciprocal power-of-two square

Sampling the 30,000-digit `arctan(sqrt(2)/4)` computation put most of
its time in the sine/cosine evaluations used to refine the arctangent.
Its squared midpoint instead permits a positive real integral for
`atan(x)/x` to be evaluated by binary splitting at a short dyadic
argument. A bounded linear correction handles the difference between
that dyadic and the actual squared midpoint. The general refinement
remains available when the square is not close enough.

Release builds, one worker, cache off, seven measured calls per
A/B/B/A leg after warm-up. The control for each pair uses the same
backend without the arctangent change. Mathematica figures are for
Wolfram Engine 15.0.0 (five measured calls after warm-up). Printing
and checking are untimed. All figures are medians.

| Digits | Rust before → after, M instructions | GMP before → after, M instructions | Mathematica, M instructions | Rust / Mathematica | GMP / Mathematica |
|---:|---:|---:|---:|---:|---:|
| 5,000 | 91.905 → 23.683 | 56.655 → 20.625 | 25.544 | 0.93× | 0.81× |
| 30,000 | 1,951.709 → 396.584 | 598.203 → 158.860 | 396.011 | 1.00× | 0.40× |

At 30,000 digits the paired wall-time medians fell from 132.14 to
28.14 ms on Rust and from 41.43 to 10.18 ms with GMP. Both builds
returned identical exact endpoints for all 56 numeric workloads.
Only the two arctangent enclosures changed from the control; both
retained the requested width and contained the refined reference.
