# Retired instructions when writing exact polynomial matrix entries

An expanded matrix entry has one coefficient denominator. If that
common denominator is a power of two, normalize coefficients as dyadics
and convert the reduced values to exact rationals. This replaces a gcd
and divisions for each coefficient with binary shifts. Entries over
integers need no normalization; other denominators keep the rational
path. Reuse the temporary factor vector across terms.

Paired release runs against `6086c2d9`, five process pairs and five runs
per process; matrix construction and answer checking were outside the
counted region. The A/A screens put the relative floor at about 2% for
these workloads. The run also included independent printing and Jacobian
changes; neither is called in the measured matrix-power region. No
reference engine was rerun.

| Workload | Before | After | Change |
| --- | ---: | ---: | ---: |
| `TimePow4.time_D[0]` | 22,232,149 | 21,194,180 | −4.67% |
| `TimePow16.time_B[0]` | 14,154,732 | 12,499,221 | −11.70% |
| `TimePow16.time_C[0]` | 4,853,410 | 3,776,847 | −22.18% |
| `TimePow16.time_D[0]` | 5,296,796,357 | 4,555,741,154 | −13.99% |
