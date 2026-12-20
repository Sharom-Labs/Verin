# Polynomial factoring against Mathematica 15

Berlekamp elimination uses compact rows; polynomial Euclid delays reduction
for small moduli. Hensel lifting uses short, fixed-base corrections when the
precision is modest. Short lifts can supply exact factors or prove that no
subset has a bounded integral logarithmic derivative. A completely split
modular image gets one short lift and an exact linear-divisor check before
any subset search. General recombination remains the fallback.

The baseline was `f60ab11f` (main at the time of measurement), paired
against `15a0ee1a`. The tables use four alternating pairs of release
processes on the `just/mathematica_*.py` sweep inputs, with caches off.
Parsing, setup and printing are outside the measured region. Instruction
counts subtract the counter-read floor. Verin answers agreed exactly with
main on every completed pair. The Mathematica 15.0.0 medians are stored
measurements unless indicated otherwise.

## Univariate factoring

| Size | Main ms | Changed ms | Mathematica ms | Instruction ratio, main → changed |
|---:|---:|---:|---:|---:|
| 10 | 3.799 | 0.936 | 0.392 | 5.377× → 1.064× |
| 20 | 8.428 | 2.156 | 1.575 | 4.535× → 0.649× |
| 40 | 26.055 | 1.558 | 3.312 | 8.860× → 0.417× |
| 80 | 148.265 | 8.491 | 15.594 | 12.040× → 0.555× |
| 120 | 487.477 | 17.421 | 25.656 | 21.662× → 0.687× |
| 160 | 766.391 | 24.062 | 40.037 | 25.321× → 0.738× |
| 240 | 2678.181 | 55.492 | 84.030 | 41.940× → 0.823× |
| 320 | 6019.620 | 131.524 | 177.164 | 43.391× → 0.776× |

## Multivariate factoring

| Size | Main ms | Changed ms | Mathematica ms | Instruction ratio, main → changed |
|---:|---:|---:|---:|---:|
| 2 | 0.438 | 0.164 | 0.460 | 1.473× → 0.476× |
| 3 | 0.953 | 0.277 | 1.143 | 1.687× → 0.474× |
| 4 | 1.347 | 0.418 | 1.314 | 1.667× → 0.482× |
| 5 | 3.142 | 0.651 | 2.168 | 1.808× → 0.423× |
| 6 | 4.749 | 0.997 | 2.916 | 2.434× → 0.458× |
| 8 | 15.413 | 2.015 | 7.169 | 4.387× → 0.503× |
| 10 | 40.276 | 3.470 | 10.086 | 5.277× → 0.495× |
| 12 | 89.738 | 5.953 | 14.460 | 7.742× → 0.473× |
| 14 | 190.289 | 9.367 | 18.216 | 10.664× → 0.463× |

## Swinnerton–Dyer

| Size | Main ms | Changed ms | Mathematica ms | Instruction ratio, main → changed |
|---:|---:|---:|---:|---:|
| 2 | 0.199 | 0.109 | 0.048 | 2.329× → 1.884× |
| 3 | 0.260 | 0.254 | 0.122 | 2.010× → 1.131× |
| 4 | 0.779 | 0.431 | 0.522 | 2.040× → 0.996× |
| 5 | 82.139 | 0.818 | 2.462 | 46.213× → 0.314× |
| 6 | >20,000 (timeout) | 12.740 | 9.156 | — → 0.753× |
| 7 | >20,000 (timeout) | >20,000 (timeout) | 154.710 | — |

Size 6 uses one completed Verin sample against the stored Mathematica
number; the result matches the known irreducible polynomial coefficient
by coefficient. Size 7 had no stored number, so Mathematica was run at
reduced priority and checked against the exact known result. There is no
Verin answer or retired-instruction ratio for that size. Size 2, size 3,
and the smallest univariate size are still above parity.

## Partial-fraction integration control

The main branch in this comparison already contains the
[direct simple-pole residue path](2026-12-19-rational-integration-partial-fractions.md).
The additional changes improve factoring its denominators. Main and the
candidate agree on the full guarded result at every size. Sizes 48 and 64
had no stored Mathematica counts; they use three and one reduced-priority
Mathematica samples, respectively, with the standard antiderivative check.

| Size | Main ms | Changed ms | Mathematica ms | Instruction ratio, main → changed |
|---:|---:|---:|---:|---:|
| 2 | 0.208 | 0.202 | 1.911 | 0.066× → 0.060× |
| 4 | 0.393 | 0.354 | 4.491 | 0.065× → 0.056× |
| 8 | 0.598 | 0.530 | 12.989 | 0.035× → 0.031× |
| 16 | 0.848 | 0.612 | 52.300 | 0.013× → 0.009× |
| 24 | 1.926 | 1.061 | 238.189 | 0.007× → 0.004× |
| 32 | 3.013 | 1.614 | 1408.745 | 0.003× → 0.001× |
| 48 | 7.893 | 3.131 | 9,551.965 | 0.000785× → 0.000288× |
| 64 | 13.339 | 7.590 | 43,395.385 | 0.000286× → 0.000116× |

## Other controls

All 63 benchmark controls returned their stored answers. Three factoring
controls improved. The two apparent slowdowns in a cold process did not
repeat when tested over 11 alternating pairs of 41 samples. Separate GCD
sweeps matched main exactly and remained below Mathematica's instruction
counts. The smallest multivariate GCD measured about 2.6% more instructions
than main (1.18 million versus 1.15 million), without a wall-time increase
in the repeat run. The [original GCD comparison](2026-12-19-polynomial-gcd.md)
records the speedup before the GCD changes landed.

## Original-baseline recheck on current main

The factoring follow-up reads expanded integer sums without constructing
rational polynomials, reuses a small square-free image, and can reject a
two-leaf split from its modular constant. The baseline is `04b29abe`;
the candidate is `53395b28`. All completed paired answers matched exactly.
Mathematica 15 numbers are the stored medians. Each ratio is Verin
retired instructions divided by Mathematica retired instructions.

### Univariate

| Size | Main Verin ms | Candidate Verin ms | Mathematica ms | Instruction ratio, main → candidate |
|---:|---:|---:|---:|---:|
| 10 | 1.758 | 0.402 | 0.392 | 5.411× → 0.867× |
| 20 | 5.386 | 0.852 | 1.575 | 4.568× → 0.511× |
| 40 | 23.274 | 1.225 | 3.312 | 8.888× → 0.318× |
| 80 | 141.417 | 7.513 | 15.594 | 12.019× → 0.509× |
| 120 | 453.196 | 13.003 | 25.656 | 21.576× → 0.635× |
| 160 | 900.726 | 28.216 | 40.037 | 25.200× → 0.703× |
| 240 | 2948.872 | 60.085 | 84.030 | 41.692× → 0.793× |
| 320 | 6216.457 | 113.458 | 177.164 | 43.124× → 0.755× |

### Multivariate

| Size | Main Verin ms | Candidate Verin ms | Mathematica ms | Instruction ratio, main → candidate |
|---:|---:|---:|---:|---:|
| 2 | 0.430 | 0.113 | 0.460 | 1.483× → 0.239× |
| 3 | 0.900 | 0.151 | 1.143 | 1.694× → 0.190× |
| 4 | 1.325 | 0.179 | 1.314 | 1.672× → 0.148× |
| 5 | 2.649 | 0.284 | 2.168 | 1.818× → 0.122× |
| 6 | 8.002 | 0.404 | 2.916 | 2.435× → 0.117× |
| 8 | 21.745 | 1.163 | 7.169 | 4.388× → 0.117× |
| 10 | 50.357 | 2.191 | 10.086 | 5.300× → 0.120× |
| 12 | 125.502 | 1.782 | 14.460 | 7.742× → 0.115× |
| 14 | 219.155 | 5.031 | 18.216 | 10.652× → 0.120× |

### Swinnerton–Dyer

| Size | Main Verin ms | Candidate Verin ms | Mathematica ms | Instruction ratio, main → candidate |
|---:|---:|---:|---:|---:|
| 2 | 0.118 | 0.061 | 0.048 | 2.375× → 0.983× |
| 3 | 0.282 | 0.146 | 0.122 | 2.086× → 0.913× |
| 4 | 0.845 | 0.425 | 0.522 | 2.054× → 0.907× |
| 5 | 84.159 | 0.842 | 2.462 | 46.090× → 0.298× |
| 6 | >20,000 (timeout) | 8.023 | 9.156 | unavailable → 0.669× |
| 7 | >20,000 (timeout) | >20,000 (timeout) | 154.710 | unavailable |

At size 6 the candidate returned the unchanged polynomial, checked
coefficient by coefficient against the irreducible reference. Main did
not finish within the measurement limit. The size-7 timeout was measured
with the earlier factoring candidate; the complete recheck below records
the resolved size-7 result.

Of 63 additional workload pairs, three factoring cases were faster and
58 showed no change beyond the noise threshold. The two apparent matrix
slowdowns did not reproduce over 19 alternating pairs with 75 repetitions
per side; the candidate medians were within 0.2% of main. All controls
matched their exact stored answers.

## Complete sweep recheck

The quadratic composition shortcut certifies irreducibility of `g(x²)`
when `g` is irreducible and has a simple nonzero nonsquare root modulo an
odd prime. This avoids enumerating subsets when the modular image of
`g(x²)` has many factors. It does not infer irreducibility from a failed
lift or from consistent factor degrees alone.

Baseline: `3786d534`. Candidate: `f162b597`. Measurements alternate the
sides for five rounds, use release binaries with caching disabled, and
exclude parsing, formatting, and the counter-read floor. Ratios use
Mathematica 15 retired instructions as the denominator and reuse the
saved measurements. All completed pairs returned the same answer exactly.

For the two Swinnerton–Dyer timeouts, three pairs used a bounded baseline
instead. The baseline counts are lower bounds from a 20-second in-flight
window after setup; the candidate answers match the irreducible reference
polynomials coefficient by coefficient. No baseline answer is claimed for
those two rows. Small univariate GCD controls (sizes 50–400) use a recheck
with 31 warmed repetitions per side to reduce setup and cache noise.

### Univariate factorization

| Size | Main Verin ms | Candidate Verin ms | Mathematica ms | Instruction ratio, main → candidate |
|---:|---:|---:|---:|---:|
| 10 | 3.495 | 0.420 | 0.392 | 5.36× → 0.8701× |
| 20 | 5.553 | 1.699 | 1.575 | 4.545× → 0.5197× |
| 40 | 23.157 | 1.216 | 3.312 | 8.939× → 0.3197× |
| 80 | 141.189 | 7.656 | 15.594 | 12.01× → 0.5093× |
| 120 | 383.112 | 12.764 | 25.656 | 21.57× → 0.6351× |
| 160 | 764.203 | 23.896 | 40.037 | 25.19× → 0.7032× |
| 240 | 2510.280 | 51.758 | 84.030 | 41.7× → 0.7919× |
| 320 | 5382.228 | 97.427 | 177.164 | 43.13× → 0.7556× |

### Multivariate factorization

| Size | Main Verin ms | Candidate Verin ms | Mathematica ms | Instruction ratio, main → candidate |
|---:|---:|---:|---:|---:|
| 2 | 0.421 | 0.106 | 0.460 | 1.467× → 0.2249× |
| 3 | 0.856 | 0.142 | 1.143 | 1.673× → 0.182× |
| 4 | 1.203 | 0.172 | 1.314 | 1.649× → 0.1447× |
| 5 | 2.385 | 0.245 | 2.168 | 1.783× → 0.1201× |
| 6 | 4.426 | 0.326 | 2.916 | 2.383× → 0.1161× |
| 8 | 13.945 | 0.544 | 7.169 | 4.241× → 0.1159× |
| 10 | 34.622 | 1.030 | 10.086 | 5.073× → 0.1199× |
| 12 | 83.100 | 1.574 | 14.460 | 7.418× → 0.1144× |
| 14 | 165.406 | 2.459 | 18.216 | 10.19× → 0.1197× |

### Swinnerton–Dyer

| Size | Main Verin ms | Candidate Verin ms | Mathematica ms | Instruction ratio, main → candidate |
|---:|---:|---:|---:|---:|
| 2 | 0.115 | 0.062 | 0.048 | 2.231× → 0.9486× |
| 3 | 0.262 | 0.145 | 0.122 | 2.091× → 0.9236× |
| 4 | 0.788 | 0.394 | 0.522 | 2.072× → 0.9128× |
| 5 | 71.945 | 0.758 | 2.462 | 46.1× → 0.2936× |
| 6 | >20002.083 | 9.263 | 9.156 | >1874× → 0.7094× |
| 7 | >20002.122 | 17.673 | 154.710 | >137× → 0.09301× |

### Univariate GCD control

| Size | Main Verin ms | Candidate Verin ms | Mathematica ms | Instruction ratio, main → candidate |
|---:|---:|---:|---:|---:|
| 50 | 0.059 | 0.058 | 0.403 | 0.2984× → 0.2978× |
| 100 | 0.125 | 0.123 | 0.501 | 0.2838× → 0.2883× |
| 200 | 0.282 | 0.275 | 0.775 | 0.2963× → 0.3019× |
| 400 | 0.657 | 0.650 | 1.732 | 0.312× → 0.3116× |
| 800 | 1.649 | 1.601 | 3.657 | 0.3698× → 0.3722× |
| 1600 | 4.219 | 4.225 | 14.902 | 0.4669× → 0.4686× |
| 3200 | 13.238 | 13.321 | 15.983 | 0.6413× → 0.649× |

### Multivariate GCD control

| Size | Main Verin ms | Candidate Verin ms | Mathematica ms | Instruction ratio, main → candidate |
|---:|---:|---:|---:|---:|
| 2 | 0.131 | 0.129 | 0.389 | 0.2411× → 0.2329× |
| 4 | 0.549 | 0.531 | 1.708 | 0.2524× → 0.2469× |
| 6 | 0.364 | 0.360 | 6.415 | 0.09958× → 0.1017× |
| 8 | 0.782 | 0.768 | 6.446 | 0.1027× → 0.1025× |
| 10 | 1.533 | 1.570 | 11.826 | 0.1063× → 0.1068× |
| 12 | 2.608 | 2.647 | 19.333 | 0.1119× → 0.1132× |
| 16 | 7.140 | 7.028 | 44.336 | 0.1288× → 0.1289× |
| 20 | 16.904 | 16.748 | 109.987 | 0.1506× → 0.1495× |
| 25 | 46.940 | 46.958 | 202.422 | 0.206× → 0.2055× |

### Partial-fraction integration control

| Size | Main Verin ms | Candidate Verin ms | Mathematica ms | Instruction ratio, main → candidate |
|---:|---:|---:|---:|---:|
| 2 | 0.194 | 0.183 | 1.911 | 0.06566× → 0.05612× |
| 4 | 0.376 | 0.329 | 4.491 | 0.0648× → 0.05559× |
| 8 | 0.569 | 0.491 | 12.989 | 0.03515× → 0.0304× |
| 16 | 0.846 | 0.604 | 52.300 | 0.01302× → 0.009152× |
| 24 | 1.925 | 1.084 | 238.189 | 0.007139× → 0.003568× |
| 32 | 3.014 | 1.655 | 1408.745 | 0.002651× → 0.001334× |
| 48 | 7.794 | 3.031 | 9551.965 | 0.0007905× → 0.000289× |
| 64 | 12.677 | 5.373 | 43395.385 | 0.0002888× → 0.0001158× |

Across 63 additional workload pairs, everything matched the exact stored
answers and three factoring workloads were faster. Seven apparent matrix
slowdowns from the short run did not reproduce in a 19-pair recheck with
75 repetitions per side; their instruction medians then differed by at
most 0.42%. The GCD and partial-fraction improvements were already on the
baseline; see the [GCD](2026-12-19-polynomial-gcd.md) and
[partial-fraction](2026-12-19-rational-integration-partial-fractions.md)
reports for their original speedups.
