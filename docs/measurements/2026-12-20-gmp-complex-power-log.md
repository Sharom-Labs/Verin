# GMP on wide complex power and logarithm

The two builds use identical source (`9ff33969`), including the landed
pure-Rust numeric fixes from `6a64718e`. The default build has no GMP
dependency; the opt-in build uses shared GMP 6.3.0. One worker, release
build, cache off, seven measured calls per A/B/B/A leg after warm-up.
Wolfram Engine 15.0.0 ran the same 30,000-digit inputs, with five measured
calls after warm-up. Printing and result verification were untimed.

| Workload | Rust M instructions | GMP M instructions | Change | Mathematica M instructions | GMP / Mathematica |
|---|---:|---:|---:|---:|---:|
| `power_complex_30000` | 3,701.267 | 1,779.709 | −51.9% | 1,252.013 | 1.42× |
| `log_complex_30000` | 1,369.931 | 1,093.034 | −20.2% | 651.099 | 1.68× |

Median wall times (Rust / GMP / Mathematica) were 246.25 / 127.71 /
83.49 ms for power and 96.78 / 79.75 / 41.15 ms for log. For each row,
every GMP instruction sample was lower than every default-build sample.
Neither row reaches Mathematica's instruction count on this engine
snapshot.

Both Verin builds returned identical exact rectangle endpoints in every
leg. Both rectangles satisfied the requested width and enclosed the
separately refined Wolfram value. Installed Python wheels with and
without `gmp` also returned byte-identical exact enclosure text for
both inputs.

A separate A/B/B/A check of all 56 numeric workloads found identical
exact enclosures, all checked against independent references. None
regressed in instructions by more than both 2% of the default-build
median and the sample spread of each build.
