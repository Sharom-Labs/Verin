# Multivariate polynomial factoring against Mathematica 15

The fraction reader batches wide polynomial sums instead of copying a
larger sparse numerator at each addition. When the partial derivatives of
an expanded integer polynomial are proportional, an exact triangular
coordinate change can reduce factoring and square-free decomposition to
one variable. The proportionality checks prove the change valid on the
entire polynomial. The checked univariate factors are substituted back
into the original variables; the general Wang lifting path remains the
fallback.

## Paired measurements

Verin release `1532fa33` versus `2f2bc954`, five alternating paired
rounds from the `just/mathematica_*.py` sweep inputs. Parsing,
setup, warm-up, and result formatting are outside the measured region.
Retired instructions subtract the counter-read floor. Mathematica 15.0.0
columns are stored December 19 medians; the Wolfram kernel was not rerun.
Each Verin pair returned the same complete canonical factorization, and
the stored Mathematica comparison also matched at every size.

| Size | Main ms | Changed ms | Mathematica ms | Instruction ratio, main → changed |
|---:|---:|---:|---:|---:|
| 2 | 0.422 | 0.323 | 0.460 | 1.460× → 0.520× |
| 3 | 0.866 | 0.324 | 1.143 | 1.680× → 0.577× |
| 4 | 1.299 | 0.441 | 1.314 | 1.651× → 0.528× |
| 5 | 2.582 | 0.741 | 2.168 | 1.793× → 0.481× |
| 6 | 4.993 | 1.161 | 2.916 | 2.401× → 0.527× |
| 8 | 15.853 | 2.127 | 7.169 | 4.308× → 0.528× |
| 10 | 38.380 | 4.086 | 10.086 | 5.117× → 0.557× |
| 12 | 95.780 | 6.612 | 14.460 | 7.462× → 0.553× |
| 14 | 191.055 | 10.175 | 18.216 | 10.618× → 0.542× |

The paired control run covered 63 workloads, including other factoring
and rational-function cases. All 63 matched their stored exact answers.
Three workloads were faster, and 56 showed no repeatable change in the
initial run. The four remaining cases, all small polynomial construction
or inspection calls, did not reproduce a slowdown in 13 alternating
rounds with five repeats.
