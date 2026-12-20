# Optional GMP on 30,000-digit numerics

This is the earlier engine snapshot. For the two complex workloads after
landing the pure-Rust numeric improvements, see the
[new paired comparison](2026-12-20-gmp-complex-power-log.md).

Both Verin builds use the same source (`28f1c383`), with result caching
disabled, one worker, and release optimization. The native build loads
GMP 6.3.0 dynamically; the control has no GMP dependency. Verin uses
seven measured calls in each A/B/B/A leg, after warm-up. Wolfram Engine
15.0.0 uses five measured calls after warm-up. Counts and wall times are
medians; printing and enclosure checks are outside the timed region.

Both Verin builds produced identical exact enclosures in all 19 rows.
The enclosures had the requested width and contained a separately
refined Wolfram value. A separate paired run found identical exact
endpoints on all 56 numeric workloads, including the lower precisions.
At 30,000 digits the GMP build retired 62–79% fewer instructions than
the portable build. No lower-precision regression exceeded both 2% of
the control and the single-call sample spread of both builds.

| Workload | Rust ms | Rust M instructions | GMP ms | GMP M instructions | Mathematica ms | Mathematica M instructions |
|---|---:|---:|---:|---:|---:|---:|
| `atan_real_30000` | 26.822 | 391.702 | 6.646 | 104.358 | 37.624 | 561.238 |
| `atan_coordinate_30000` | 75.026 | 1115.757 | 20.529 | 314.982 | 43.062 | 647.964 |
| `atan_complex_30000` | 104.645 | 1573.269 | 27.371 | 428.751 | 49.082 | 723.798 |
| `asin_complex_30000` | 212.767 | 3194.580 | 69.487 | 1061.022 | 72.341 | 1072.212 |
| `log_complex_30000` | 113.505 | 1627.179 | 29.508 | 443.799 | 42.692 | 648.914 |
| `power_real_30000` | 6.075 | 93.950 | 1.433 | 20.625 | 3.198 | 47.142 |
| `power_complex_30000` | 285.236 | 4074.874 | 79.816 | 1211.375 | 87.181 | 1250.501 |
| `neighbor_exp_real_30000` | 8.540 | 139.385 | 2.626 | 41.242 | 17.098 | 239.363 |
| `neighbor_exp_complex_30000` | 21.538 | 343.166 | 6.059 | 96.409 | 27.222 | 384.632 |
| `neighbor_exp_algebraic_30000` | 49.826 | 767.700 | 17.490 | 268.904 | 16.783 | 236.547 |
| `neighbor_sin_real_30000` | 0.338 | 4.741 | 0.090 | 1.138 | 15.121 | 214.562 |
| `neighbor_cos_complex_30000` | 0.365 | 4.968 | 0.120 | 1.395 | 55.164 | 750.646 |
| `neighbor_sin_algebraic_30000` | 1.727 | 25.623 | 0.444 | 6.474 | 15.817 | 216.112 |
| `neighbor_sqrt_real_30000` | 1.759 | 26.147 | 0.465 | 6.618 | 0.381 | 5.638 |
| `neighbor_sqrt_complex_30000` | 5.822 | 88.716 | 1.385 | 19.684 | 1.263 | 19.040 |
| `neighbor_cube_root_30000` | 4.872 | 72.608 | 1.274 | 18.235 | 2.153 | 32.963 |
| `neighbor_gamma_half_30000` | 2.471 | 38.487 | 0.591 | 8.176 | 3.735 | 57.036 |
| `neighbor_atan_algebraic_30000` | 133.426 | 2029.223 | 43.363 | 666.585 | 26.424 | 395.739 |
| `neighbor_log_algebraic_30000` | 62.588 | 969.516 | 23.113 | 368.339 | 36.207 | 531.545 |

The default remains pure Rust. The measured cutoff is conservative:
GMP is enabled only for large operand shapes, not all arithmetic. Calls
with hard limits or operands outside the bounded native range use Rust.
The option closes the measured complex log and power instruction gaps on
this configuration; algebraic exp and both square-root rows still used
more instructions than Mathematica in this run.
