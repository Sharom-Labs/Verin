# Native transform images past the GCD packing limit

The packed-division budget also used to disable the 65,537 transform
field. For low-height inputs this put a sharp cost jump just above
50,000 input coefficients: the alternate prime uses larger transforms,
and its reconstruction computes both modular quotients separately.

The transform field now gets one bounded attempt even when packed
integer division is too expensive. Keep the checks that both leading
terms survive and that the integer lifts multiply back exactly. Reuse
the half-GCD relation if it recovers the cofactors; otherwise divide in
the same transform field and check those lifted cofactors. If neither
certifies the answer, keep the previous prime and CRT fallbacks. The
packed integer-division budget itself is unchanged.

## Isolating the dispatch cliff

A first experiment extended the image dispatch without changing
cofactor division. Each cell is one isolated, uncached exact GCD call
with a five-second watchdog. At every size the entire divisor and both
cofactors agreed between the two builds. The size is the planted
common degree, about half the input degree.

| Size | Previous → transform (B instructions) | Previous → transform (ms) |
|---:|---:|---:|
| 24,900 | 1.49 → 1.50 | 84 → 83 |
| 25,000 | 10.80 → 1.48 | 814 → 85 |
| 26,000 | 11.39 → 1.47 | 857 → 85 |
| 28,000 | 13.99 → 2.03 | 1,085 → 117 |
| 30,000 | 14.66 → 2.09 | 1,180 → 125 |
| 32,700 | 16.63 → 2.23 | 1,458 → 133 |
| 34,000 | 19.35 → 3.19 | 1,624 → 232 |
| 40,000 | 21.18 → 3.34 | 1,787 → 202 |

On the unmodified public build the process watchdog fired at 26,000,
28,000, 30,000, and 32,700. In those same pairs Mathematica checked every
coefficient and its timed operations took 0.697, 0.766, 0.854, and 1.005
seconds. The Verin caps include setup; they do not provide a numeric
ratio of completed operation times.

## Cofactor recovery without a terminal half-GCD row

The final implementation was also checked on input degree 56,000, with
five different planted divisor degrees. In each low-height case all
three candidate calls recovered the independently constructed divisor
and both cofactors; coprimality was known independently modulo 2.
The high-height control is outside the new dispatch and both builds
hit the cap. Timings exclude constructing or checking the polynomials.

| Planted degree | Control completions / 3 | Candidate completions / 3 | Candidate median (s) |
|---:|---:|---:|---:|
| 0 | 1 | 3 | 0.893 |
| 1,000 | 0 | 3 | 1.478 |
| 14,000 | 0 | 3 | 1.783 |
| 28,000 | 1 | 3 | 0.703 |
| 42,000 | 1 | 3 | 0.295 |
| 14,000 (high height) | 0 | 0 | — |

## Public operation with the completed dispatch

Three alternating fresh processes per build and size, cache disabled,
five-second watchdog. Medians below use the completed calls on each
build, not the capped calls. The operation time includes expression
conversion but excludes parsing and printing. Separate candidate calls
verified every printed coefficient at all ten sizes.

| Size | Completed, previous → new (out of 3) | Previous → new (B instructions) | Previous → new (s) |
|---:|---:|---:|---:|
| 16,800 | 3 → 3 | 0.948 → 0.952 | 0.275 → 0.319 |
| 24,300 | 3 → 3 | 1.757 → 1.760 | 0.456 → 0.589 |
| 24,900 | 3 → 3 | 1.824 → 1.829 | 0.624 → 0.747 |
| 25,000 | 3 → 3 | 11.160 → 1.819 | 3.419 → 0.565 |
| 26,000 | 3 → 3 | 11.786 → 1.829 | 3.518 → 0.550 |
| 28,000 | 1 → 3 | 14.383 → 2.410 | 2.994 → 0.803 |
| 30,000 | 2 → 3 | 15.090 → 2.505 | 2.752 → 0.554 |
| 32,700 | 1 → 3 | 17.109 → 2.674 | 3.239 → 0.656 |
| 34,000 | 0 → 3 | — → 3.711 | — → 1.037 |
| 40,000 | 0 → 3 | — → 3.891 | — → 1.402 |

The count is effectively unchanged below the cliff; elapsed times there
vary without a dispatch change. At sizes 25,000 and 26,000, where all
pairs completed, instructions fell by 84% and elapsed medians fell by
more than 80%. Above those sizes the control medians describe only the
calls that finished, not the capacity of either engine.
