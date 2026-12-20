# Polynomial GCD against Mathematica 15

Dense univariate inputs use a small-prime image. Its degree bounds the
integer GCD degree; packed integer evaluation proves exact cofactor
identities before accepting the reconstruction. The established multi-prime
method remains the fallback. Large expanded inputs are read term by term
instead of repeatedly copying a growing partial sum. For multivariate
inputs, a degree-lowering leading-term cancellation can settle the GCD
with one dense exact division: the candidate divides the difference, and
if it divides either input it also divides the other. The cofactor of the
second input then follows by subtraction.

## Paired measurements

Release Verin at `97e2f2c3` versus `4aadc193`, with three alternating
paired rounds using the `just/mathematica_*.py` sweep inputs. Only CAS work
is timed; parsing, setup, and exact result comparison are outside the
measured region. The counter-read floor is subtracted. Mathematica 15.0.0
numbers are the stored December 19 medians on the same Apple M2; Mathematica
was not rerun. Each pair returned the same complete canonical polynomial;
the stored baselines were also checked against Mathematica.

| Sweep | Size | Main ms | Changed ms | Mathematica ms | Instruction ratio, main → changed |
|---|---:|---:|---:|---:|---:|
| Univariate | 50 | 0.475 | 0.150 | 0.403 | 2.122× → 0.470× |
| Univariate | 100 | 1.138 | 0.248 | 0.501 | 2.967× → 0.404× |
| Univariate | 200 | 3.801 | 0.489 | 0.775 | 4.927× → 0.400× |
| Univariate | 400 | 13.436 | 0.945 | 1.732 | 8.426× → 0.393× |
| Univariate | 800 | 50.906 | 1.877 | 3.657 | 15.073× → 0.427× |
| Univariate | 1600 | 227.132 | 5.300 | 14.902 | 27.860× → 0.523× |
| Univariate | 3200 | 786.978 | 12.745 | 15.983 | 51.216× → 0.700× |
| Multivariate | 2 | 0.136 | 0.135 | 0.389 | 0.237× → 0.231× |
| Multivariate | 4 | 0.742 | 0.601 | 1.708 | 0.390× → 0.256× |
| Multivariate | 6 | 4.381 | 0.396 | 6.415 | 1.321× → 0.107× |
| Multivariate | 8 | 15.420 | 0.893 | 6.446 | 2.276× → 0.109× |
| Multivariate | 10 | 47.474 | 1.592 | 11.826 | 3.464× → 0.113× |
| Multivariate | 12 | 126.542 | 2.856 | 19.333 | 5.079× → 0.119× |
| Multivariate | 16 | 481.012 | 7.571 | 44.336 | 9.547× → 0.134× |
| Multivariate | 20 | 1826.556 | 18.928 | 109.987 | 16.866× → 0.154× |
| Multivariate | 25 | 13384.068 | 52.717 | 202.422 | 59.634× → 0.210× |

Across 607 workload pairs on the earlier main revision, the candidate
returned the same answers as main. Rechecks on current main used seven
paired rounds for 49 workloads (GCD and factoring controls and the cases
flagged by the broad pass). All 49 matched the exact stored answers;
47 were unchanged within the measured noise and two were faster. No
retired-instruction slowdown reproduced in those controls.
