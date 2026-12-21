# Reusing the multiplier between short-ratio series blocks

Wide arctangent and inverse hyperbolic tangent already sum short rational
series in exact blocks. Combining those blocks used a fresh bounded
quotient every time, although the ratio between successive blocks is
constant. Compute that multiplier once, then use progressively shorter
prefixes on the coarser grids. The stored multiplier carries eight guard
bits; dropping its unused low bits and rounding the product together cost
less than two local units, the same allowance as the previous quotient.
The exact block sums and their tail bound are unchanged.

Default Rust backend, release builds, one worker and cache off. The table
shows median retired instructions for seven measured calls after warm-up
per A/B/B/A leg. Every 30,000-digit enclosure met the requested width,
contained the stored independently refined reference and shared an
intersection with the other three enclosures in each component.

| Workload | Before (million) | After (million) | Change |
|---|---:|---:|---:|
| Complex logarithm | 912.49 | 789.60 | −13.5% |
| Coordinate arctangent | 532.62 | 476.57 | −10.5% |
| Complex arctangent | 835.64 | 761.26 | −8.9% |
| Complex power | 3,115.00 | 2,990.66 | −4.0% |

All four reductions exceed both 2% and the spread of the paired samples.
Complex logarithm still uses 1.22 times the instructions of the stored
Wolfram Engine 15.0.0 result; complex arctangent uses 1.05 times its
corresponding stored result.
