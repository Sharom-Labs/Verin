# Whole GMP products in wide constant series

The portable constant series splits wide balanced products into smaller
ones. With GMP enabled this also split products that GMP could handle
whole, leaving much of a wide complex logarithm in Rust multiplication
and interpolation. Delegate eligible products before splitting; keep the
existing split when GMP is unavailable or the run has hard limits.

Both release builds used shared GMP 6.3.0, one worker and cache off.
The control predates the dispatch change. Measurements are medians of
seven calls per A/B/B/A leg after warm-up, excluding printing and
verification. Wolfram Engine 15.0.0 counts are from five calls after
warm-up on the same inputs.

| Workload | Control M instructions | New M instructions | Change | Mathematica M instructions | New / Mathematica |
|---|---:|---:|---:|---:|---:|
| `log_complex_30000` | 1,093.583 | 470.882 | −56.9% | 651.099 | 0.72× |
| `power_complex_30000` | 1,781.432 | 1,156.395 | −35.1% | 1,252.013 | 0.92× |
| `atan_complex_30000` | 1,042.438 | 454.418 | −56.4% | 723.511 | 0.63× |
| `atan_coordinate_30000` | 771.312 | 332.971 | −56.8% | 647.649 | 0.51× |

Median wall times fell from 83.54 to 30.41 ms for complex log and from
128.97 to 75.37 ms for complex power. Across all 56 numeric workloads,
no instruction increase exceeded both 2% of the control median and the
sample spread of each build. Every exact enclosure matched both the
GMP control and the previously measured pure-Rust build. All enclosures
satisfied the requested width and contained the refined reference values.

The largest remaining excess instruction count in the measured set is
`neighbor_atan_algebraic_30000`: 596.880 M versus 396.011 M (1.51×).
The 5,000-digit case has a larger ratio but a smaller absolute excess:
57.404 M versus 25.544 M (2.25×).
