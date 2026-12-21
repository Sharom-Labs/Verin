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

## Irregular and repeated supplied poles

A separate check used proper fractions with numerator `x**2 + 1` and
roots `1², 2², …, n²`, each either simple or double. The irregular
simple-pole path already beats the checked Mathematica reference; it
needs no arithmetic-progression assumption.

An operation profile at 288 double poles put most of the work in integer
arithmetic under the general decomposition, which expands the
supplied denominator and factors it again. The split-linear path now
also handles positive pole multiplicities, including distinct affine
factors defining the same root. At each root it computes the short
Taylor jet of the cofactor by a balanced product over the integers and
uses exact local series division for the principal part. Nonmonic
scales and domain exclusions are preserved.

The irregular/repeated timings use the same cold operation and retired
instruction counters as the earlier measurements. Every retained Verin
answer was checked coefficient by coefficient at every pole. The
repeated check used the product of the root differences for the double
pole and its logarithmic derivative for the simple pole. The
Mathematica version was 15.0.0; at the larger repeated rungs it returned
an undecomposed product of powers, so those timings are not speed
comparisons for a completed partial fraction decomposition.

| Roots | Pole order | Control Verin (s) | New Verin (s) | Checked Mathematica (s) | Control / new / Mathematica instructions (billions) |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 432 | 1 | 0.0167 | 0.0177 | 0.588 | 0.315 / 0.315 / 1.979 |
| 648 | 1 | 0.0471 | 0.0468 | 1.307 | 0.902 / 0.902 / 4.435 |
| 972 | 1 | 0.138 | 0.167 | 3.350 | 2.742 / 2.743 / 9.911 |
| 48 | 2 | 0.0145 | 0.00150 | 0.567 | 0.157 / 0.022 / 1.409 |
| 96 | 2 | 0.0578 | 0.00548 | 4.187 | 0.744 / 0.084 / 9.585 |
| 128 | 2 | 0.128 | 0.00996 | — | 1.580 / 0.155 / — |
| 192 | 2 | 0.802 | 0.0296 | — | 9.695 / 0.372 / — |
| 288 | 2 | 2.560 | 0.0699 | — | 31.184 / 0.976 / — |
| 384 | 2 | 8.860 | 0.148 | — | 104.578 / 2.039 / — |

There are three interleaved cold samples per Verin cell. Irregular
simple-pole instructions are essentially unchanged; the wall difference
at 972 is not an instruction regression. At 384 double poles, the new
path uses 98% fewer instructions. There is no checked Mathematica timing
at 128 double poles within the measurement deadline, or a completed
decomposition at the larger repeated rungs. No speed ratio is reported
for those rows.
