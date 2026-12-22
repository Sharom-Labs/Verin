# Crossover after the balanced transform change

The faster native transform changes the dense integer GCD dispatch
crossover. Try it above 27,648 coefficients rather than 32,768. The
fused modular image and packed division still handle smaller dense
inputs, including the size-9,600 regression. Exact reconstruction and
all fallback conditions are unchanged.

An exploratory 24,576-coefficient cutoff saved instructions at sizes
12,400 and 12,800 but added about 10% at 13,200. The padding crossover
matters as well as the cost of the butterflies. A finer sweep kept the
new cutoff above the dip: the transform used fewer instructions at
sizes 14,000, 14,300, 14,400, 14,600, 14,800, 15,200, 15,600, 16,000,
and 16,200. The full polynomial driver compared exact divisors and both
cofactors across the exploratory boundary as well.

## Five-second public comparisons

Control `13d78aa0`, candidate `1ea67592` (after merging `bc130c0f`).
Three alternating fresh-process pairs per size, cache off and no warm-up.
All 54 invocations completed. Separate capped calls compared the entire
printed divisor at all nine sizes; all matched.

| Size | Control → candidate (M instructions) | Control → candidate (s) |
|---:|---:|---:|
| 9,600 | 609 → 609 | 0.257 → 0.255 |
| 12,800 | 991 → 991 | 0.451 → 0.465 |
| 13,200 | 1,095 → 1,098 | 0.451 → 0.485 |
| 13,600 | 1,100 → 1,100 | 0.498 → 0.503 |
| 14,000 | 1,155 → 1,084 | 0.491 → 0.407 |
| 14,800 | 1,278 → 1,125 | 0.505 → 0.380 |
| 15,200 | 1,387 → 1,324 | 0.518 → 0.405 |
| 16,000 | 1,456 → 1,166 | 0.606 → 0.364 |
| 24,300 | 1,751 → 1,756 | 0.606 → 0.620 |

Ten fresh Mathematica 15.0.0 comparisons, five at each size, completed
under the cap and passed the independent full-coefficient check. At
16,000, Verin and Mathematica ran in 0.417 s and 0.426 s (0.98×), with
1.17B and 1.38B instructions. At 24,300, where dispatch did not change,
the medians were 0.621 s and 0.699 s (0.89×), with 1.76B and 2.21B
instructions. The runs no longer show the earlier wall deficit at either
size. The change of wall ratio at 24,300 reflects run-to-run variation,
not the adjusted cutoff.
