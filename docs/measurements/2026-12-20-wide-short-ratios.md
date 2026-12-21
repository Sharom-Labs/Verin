# Short-ratio series on shrinking grids

After the [algebraic arctangent](2026-12-20-algebraic-arctangent.md),
complex power, arcsine, and logarithm had the largest remaining excess
instruction counts on the default backend. A profile of the complex
power showed wide exact products in its short-ratio arctangent as well
as the subsequent sine, cosine and exponential. Complex arcsine instead
spent most of its time refining dense arguments with sine/cosine and
exponential; it is a control for the short-ratio change.

Above 65,536 working bits, short-ratio arctangent and inverse hyperbolic
tangent sum smaller exact blocks and combine them from the last block.
The geometric prefactor pays for a coarser grid on later blocks. This
bounds both the largest integer products and the accumulated rounding
error. The earlier split remains in use below that threshold.

Release builds, one worker and cache off, medians of seven measured
calls per A/B/B/A leg after warm-up. Control and candidate use the same
backend; the optional backend is shared GMP 6.3.0. Mathematica numbers
are stored Wolfram Engine 15.0.0 medians for the same inputs. Printing
and verification were untimed. Counts are millions of instructions.

| Workload (30,000 digits) | Rust before → after | GMP before → after | Mathematica | Rust / Mathematica | GMP / Mathematica |
|---|---:|---:|---:|---:|---:|
| Complex power | 3,703.94 → 3,241.56 | 1,156.25 → 1,071.80 | 1,250.46 | 2.59× | 0.86× |
| Complex arcsine | 3,020.47 → 3,017.63 | 942.67 → 944.99 | 1,071.26 | 2.82× | 0.88× |
| Complex logarithm | 1,368.38 → 909.09 | 472.13 → 385.62 | 648.77 | 1.40× | 0.59× |
| Complex arctangent | 1,312.79 → 833.13 | 454.89 → 380.61 | 723.51 | 1.15× | 0.53× |
| Coordinate arctangent | 921.82 → 531.58 | 334.26 → 233.10 | 647.65 | 0.82× | 0.36× |

Power, log and both arctangent improvements exceed 2% and the spread of
both builds' instruction samples. The arcsine differences are within
that tolerance. The two candidate builds returned identical exact
endpoints on all 56 numeric workloads. Each result enclosed the refined
reference and met the requested width. An independent linear-series
test also checked the new path at 66,000 bits.
