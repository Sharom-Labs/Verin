# Wide numeric enclosures and the integer backend

The first large avoidable cost was routing small odd rational powers through
`exp(log(x) × p/q)`. The numerical evaluator now takes a small-degree root
directly. It keeps an exact root of successively larger prefixes, then gives
the last Newton correction an explicit enclosure radius. Positive exact
radicals of compatible degrees can also share one root. No principal-branch
rule is changed for nonpositive or nonreal inputs.

For the wider functions, the existing algorithms already grow precision in
stages. Newton reciprocal steps and chunk reconstruction now multiply just
the correction rather than multiplying the identity part as well. Binary
splitting no longer builds the unused numerator product down the right
spine. Wide ball quotients use a fixed-grid reciprocal with an outward
perturbation bound; exact quotients still verify their remainders. Trying
that division throughout the series and using an approximate final lift on
all square roots regressed some controls and were not retained.

## Portable build

Paired `4014ceb9` against `9ea07407` on ARM64, one engine thread, rolling baselines off.
Each Verin side was run in two independent processes (A/B/B/A), with seven
measured repetitions per workload in each. Mathematica 15.0.0 used five
measured repetitions after warm-up. Medians below measure evaluation only,
not parsing, serialization, or verification. Instructions are the primary
metric; times are elapsed milliseconds. The tolerance per row is the largest
of 2%, 300 instructions, and the observed within-side instruction spread.

All 56 numeric workloads passed on both builds. Each component's exact
enclosure had width at most ten to the negative requested digits relative
to the result magnitude, the two builds' enclosures overlapped, and both
contained the independent Mathematica reference computed with 40 extra
digits (with a margin for the last exported decimal digit). Twenty workloads
used fewer instructions beyond tolerance, 36 were within tolerance, and
none regressed beyond tolerance.

| Workload | Main ms | Verin ms | Mathematica ms | Verin/main instructions | Verin/Mathematica instructions |
|---|---:|---:|---:|---:|---:|
| `neighbor_cube_root_1000` | 0.770 | 0.020 | 0.052 | 0.034× | 0.555× |
| `neighbor_cube_root_30000` | 87.713 | 4.936 | 2.171 | 0.056× | 2.110× |
| `neighbor_sqrt_real_30000` | 1.651 | 1.807 | 0.394 | 0.995× | 4.426× |
| `neighbor_sqrt_complex_30000` | 7.302 | 5.910 | 1.269 | 0.759× | 4.454× |
| `power_real_30000` | 12.211 | 6.222 | 3.038 | 0.488× | 1.908× |
| `power_complex_30000` | 312.700 | 268.081 | 84.371 | 0.913× | 3.165× |
| `neighbor_exp_algebraic_30000` | 62.081 | 53.789 | 16.179 | 0.892× | 3.151× |
| `asin_complex_30000` | 265.948 | 219.777 | 71.233 | 0.914× | 2.898× |
| `neighbor_atan_algebraic_30000` | 148.808 | 141.141 | 25.742 | 0.943× | 4.980× |
| `neighbor_log_algebraic_30000` | 76.204 | 63.977 | 34.905 | 0.911× | 1.773× |

## Backend isolation (not shipped)

An exact integer microbenchmark used the same seeded operands on both
sides and compared each result against independent exact arithmetic.
It excludes input construction; GMP reuses output buffers in this probe.
At 99,658 bits (199,316-bit dividend for the division), GMP 6.3.0 reduced
balanced multiplication from 13.84 million instructions / 1.024 ms to 2.06
million / 0.147 ms, and quotient/remainder division from 53.81 million /
3.331 ms to 4.96 million / 0.369 ms. The instruction factors were 6.73× and
10.84× respectively. Verin's portable multiplication uses Karatsuba at
this size, and its ordinary multi-limb division uses Knuth's long division.

A separate local build of the same numerical code substituted GMP's limb
multiplication for operands of at least 128 limbs and its quotient/remainder
operation for a divisor of at least 128 limbs and a dividend at least 64
limbs longer. No other arithmetic dispatch was changed. Both builds again
passed all 56 enclosure checks. Mathematica timings and counts are the same
reference samples as above.

| Workload | GMP-backed Verin ms | Mathematica ms | GMP-backed/portable instructions | GMP-backed/Mathematica instructions |
|---|---:|---:|---:|---:|
| `neighbor_cube_root_1000` | 0.031 | 0.052 | 1.005× | 0.559× |
| `neighbor_cube_root_30000` | 1.282 | 2.171 | 0.261× | 0.551× |
| `neighbor_sqrt_real_30000` | 0.482 | 0.394 | 0.264× | 1.168× |
| `neighbor_sqrt_complex_30000` | 1.396 | 1.269 | 0.232× | 1.032× |
| `power_real_30000` | 1.459 | 3.038 | 0.229× | 0.437× |
| `power_complex_30000` | 75.622 | 84.371 | 0.287× | 0.909× |
| `neighbor_exp_algebraic_30000` | 18.336 | 16.179 | 0.359× | 1.133× |
| `asin_complex_30000` | 74.560 | 71.233 | 0.343× | 0.995× |
| `neighbor_atan_algebraic_30000` | 45.946 | 25.742 | 0.339× | 1.690× |
| `neighbor_log_algebraic_30000` | 24.652 | 34.905 | 0.390× | 0.691× |

This isolates the backend as a substantial remaining cost. It does not
claim instruction parity where the portable or experimental ratio is above
one. Three small controls in the experimental build rose by 2.2–3.2% against
the portable build; the non-regression claim above is for the portable
candidate only. GMP was a local measurement overlay, not a linked
dependency or an alternate runtime path in the change. The decision on
FLINT remains deferred; it is not a default backend.
