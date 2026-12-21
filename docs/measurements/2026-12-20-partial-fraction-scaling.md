# Partial fractions at scale for split denominators

The [near-second comparison](algebra-near-second.md) already avoided
expanding and refactoring denominators supplied as distinct linear
factors. On its equally spaced poles, the next avoidable cost was
computing every pairwise root difference to obtain the residue denominators.

For sorted roots `r_i = a + i h` with last index `m`, the derivative of
the monic denominator at `r_i` is `h^m (-1)^(m-i) i! (m-i)!`. The ratio
of successive derivatives is exactly `-(i+1)/(m-i)`. The algorithm checks
the spacing, then computes the integer weights by that recurrence and
applies the common `h^m` scale once to the denominator's leading
coefficient. It works for exact rational roots, not just consecutive
integers. After sorting it uses linearly many arithmetic operations for
the weights, not linear bit complexity: the integers in the output grow
with the number of poles.

Zero residues still retain their original pole exclusions. Nonuniform
poles use the existing pairwise product; repeated poles and irreducible
factors use the general decomposition. The regression cases include
nonunit integral and nonintegral spacing, nonmonic factors, and cancelled
poles.

## Checked results

The registered `apart_univariate` input has consecutive integer poles
and numerator `x^2+1`. The
Mathematica 15.0.0 timings are the stored exact checked pairs from the
[earlier calibration](algebra-near-second.md). Its closest rung to one
second is 1,152 poles. Three fresh calls per Verin build and rung were
interleaved without warming the cache. The whole Verin invocation,
including parsing and printing, was capped at 10 s. Each output was
verified as a sum with one term at each pole, using the independent
product of all differences rather than the optimized recurrence.

| Poles | Prior Verin (s) | New Verin (s) | Stored Mathematica (s) | Prior / new / Mathematica instructions (billions) |
| ---: | ---: | ---: | ---: | ---: |
| 432 | 0.0180 | 0.00262 | 0.117 | 0.219 / 0.033 / 1.908 |
| 648 | 0.0297 | 0.00487 | 0.268 | 0.568 / 0.059 / 4.247 |
| 972 | 0.0812 | 0.0106 | 0.609 | 1.602 / 0.117 / 9.478 |
| 1,152 | 0.133 | 0.0145 | 0.833 | 2.505 / 0.157 / 13.307 |
| 1,536 | 0.330 | 0.0350 | — | 5.460 / 0.269 / — |

The control precedes the residue recurrence. At 1,152 poles the new
operation is about 9.2 times faster than that control; median whole-process
time including the large output falls from 0.209 s to 0.093 s. The
largest three checked pairs (648, 972, 1,152) give these local log-log
slopes, not asymptotic predictions:

| Metric | Prior Verin | New Verin | Stored Mathematica |
| --- | ---: | ---: | ---: |
| Wall time | 2.59 | 1.90 | 1.98 |
| Retired instructions | 2.58 | 1.71 | 1.98 |

For rational progressions with spacing `1/3`, the independently checked
432- and 648-pole operation medians fell from 0.196 and 0.543 s to
0.0116 and 0.0400 s, respectively. The integer-square controls exercise the
irregular fallback instead; they do not use the recurrence. There are no
stored Mathematica comparisons for these controls.

## Reproduction

Regenerate the inputs using `apart_univariate` in `just/mathematica_sweeps.py`.
Run the release `sweep` executable with `repeats=1`, `warm_up=false`, and
`VERIN_CACHE=off`. Measure in fresh capped processes and compare with the
stored Mathematica rows. To collect a separate fresh reference, use:

```sh
just bench-mathematica sweeps --limit 10 --verin-timeout 10 --stop 10 \
    --point apart_univariate:432 --point apart_univariate:648 \
    --point apart_univariate:972 --point apart_univariate:1152 \
    --store target/partial-fraction-scaling.json
```
