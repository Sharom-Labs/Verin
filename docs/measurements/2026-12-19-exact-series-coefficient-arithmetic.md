# Faster exact series coefficient arithmetic

The high-order series spent most of their work in rational arithmetic inside
quadratic recurrences and convolution. Each term could require several
large integer GCDs, even when the result had substantial known denominator
structure.

- For dense series whose coefficients become integers after multiplying the
  degree-`k` coefficient by `k!`, exponential and unit-denominator division
  can use integer binomial convolution. In this basis the differential
  equation for exponential and the product equation for division involve
  only integer operations. Normalize the rationals once, on output. Direct
  division also avoids constructing and multiplying by a separate reciprocal.
- For a dense rational product in the ordinary basis, clear denominators
  once per factor, then use the existing packed integer polynomial product.
  Restore the common denominator only for coefficients below the remainder.
  A bound on the common denominator keeps this path from packing very large
  inputs merely because their denominators are unrelated.

The existing paths remain for small or symbolic inputs and for cases where
the integer representation does not apply. Coefficient indices, truncation,
branch guards and evidence handling are unchanged.

## Paired measurements

Verin main `97e2f2c3` against `c1845ec4`, with three paired release processes
per size and alternating A/B order, using `just/mathematica_*.py`. The
measured region is the series operation (not parsing or formatting), with
the counter-read floor subtracted. Mathematica 15.0.0 times and counts are
the stored comparison medians; the kernel was not rerun. The ratio is Verin
retired instructions divided by Mathematica retired instructions.

| Series | Order | Main ms | Changed ms | Mathematica ms | Instruction ratio, main → changed |
|---|---:|---:|---:|---:|---:|
| `exp(sin(x))` | 10 | 0.01525 | 0.01371 | 0.2070 | 0.082× → 0.082× |
| | 20 | 0.04733 | 0.04629 | 0.3730 | 0.126× → 0.128× |
| | 40 | 0.5036 | 0.06738 | 1.165 | 0.413× → 0.068× |
| | 80 | 4.323 | 0.3378 | 4.599 | 1.049× → 0.090× |
| | 160 | 45.52 | 1.868 | 28.15 | 2.423× → 0.109× |
| | 320 | 524.6 | 9.993 | 316.9 | 4.102× → 0.090× |
| | 640 | 6,382 | 59.52 | 2,611 | 5.873× → 0.064× |
| `tan(x)` | 10 | 0.01467 | 0.01388 | 0.4685 | 0.037× → 0.036× |
| | 20 | 0.05012 | 0.05125 | 0.7615 | 0.069× → 0.069× |
| | 40 | 0.5540 | 0.06050 | 1.926 | 0.284× → 0.040× |
| | 80 | 5.449 | 0.2464 | 6.021 | 0.966× → 0.055× |
| | 160 | 76.77 | 1.418 | 27.49 | 2.627× → 0.072× |
| | 320 | 705.6 | 6.944 | 223.9 | 4.795× → 0.058× |
| | 640 | 9,920 | 44.98 | 1,941 | 6.997× → 0.039× |
| `log(1+x)/(1-x-x²)` | 10 | 0.05525 | 0.04988 | 0.2810 | 0.104× → 0.104× |
| | 20 | 0.06496 | 0.06837 | 0.4410 | 0.172× → 0.173× |
| | 40 | 0.3001 | 0.2910 | 0.8120 | 0.352× → 0.351× |
| | 80 | 2.180 | 0.2771 | 1.950 | 0.846× → 0.143× |
| | 160 | 11.82 | 1.384 | 6.020 | 1.591× → 0.221× |
| | 320 | 63.04 | 6.434 | 21.69 | 2.026× → 0.294× |
| | 640 | 257.7 | 43.39 | 92.29 | 2.289× → 0.492× |

All 21 sweep answers matched main exactly, and the stored comparison
checked equality with Mathematica by exact polynomial subtraction. An
independent coefficient check also verified the unique formal solutions
of `y′ = cos(x)y`, `y′ = 1 + y²`, and
`(1 - x - x²)y = log(1+x)` through each requested order.

The ten existing ring-series workload controls matched main exactly and
stayed within 0.5% of its retired instructions. Thirteen additional controls
covered linear arguments, sparse inputs, nonintegral Taylor derivatives,
symbolic coefficients, and Puiseux series. All returned the same answers;
small variations on unchanged paths did not repeat consistently (the
order-20 exponential composition initially showed +1.4%, then −1.1%).
There was no repeatable instruction regression in these controls. The
aggregate ring-series workload is only an A/B control: its stored
Mathematica comparison was not an equality check that passed.
