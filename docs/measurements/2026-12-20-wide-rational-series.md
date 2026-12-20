# Wide rational-series products

A sampled complex-power run put most of its time in integer arithmetic.
Two short rational series, for the logarithm modulus and angle, contributed
about 40% of sampled stacks. Their binary splits repeatedly multiply large,
similarly sized integers. Above the limb cutoff, split those products into
three parts and interpolate exactly rather than using two-way products at
all sizes. Small series and lopsided products retain the ordinary kernels.

The paired comparison uses `c038cad0` as control and `6f9a239d` as candidate.
It alternates A/B/B/A with seven measured calls per leg, after warm-up,
with one engine thread. Each of the 56 numeric benchmarks had to enclose the
stored independently refined reference at the requested precision on both
builds. The primary measure is median retired instructions; the noise floor
is the maximum of 2% of the control median and the sample spread of either
build. Numbers are millions of instructions, not wall-time estimates.

| Numeric workload | Control | Candidate | Change |
|---|---:|---:|---:|
| `power_complex_30000` | 4,075.7 | 3,812.2 | −6.5% |
| `log_complex_30000` | 1,629.5 | 1,368.8 | −16.0% |
| `atan_coordinate_30000` | 1,117.2 | 923.5 | −17.3% |
| `atan_complex_30000` | 1,574.8 | 1,312.2 | −16.7% |
| `atan_real_30000` | 391.7 | 360.8 | −7.9% |

No other row moved above that noise floor in either direction. In
particular, the wide algebraic exponential was unchanged; it spends its
instructions elsewhere. These gains narrow, but do not close, the gaps
against Mathematica.
