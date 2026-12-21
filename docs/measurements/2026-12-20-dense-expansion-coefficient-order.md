# Dense expansion: compact ordering past 128 bits

The [process-cap fix](2026-12-20-dense-expansion-fingerprint.md) did not
change the timed operation. A stage profile of `(1+x+y+z)^n` showed
another boundary: `n=60` used compact keys, but `n=70` fell back to the
generic builder as soon as one coefficient exceeded signed 128 bits.
At `n=110`, enumerating coefficients took about 30 ms, monomial
normalization 4 ms, generic expression materialization 76–93 ms, and
generic sum ordering and interning 41–45 ms. That boundary was a
representational cost, not additional mathematical terms.

The compact builder now ranks distinct arbitrary-width coefficients by
their exact integer order, interns each once, and carries numeric ranks
through product construction. When ranks repeat often, counting groups
products by rank; only ties within a group need factor-key comparisons.
The bounded cache for machine-width coefficients remains in place.

Three alternating, warmed operation-only A/B observations per size
against `10234839` yield these medians. Separate exact checks used the
original sweep's rational point with both revisions, and checked again
against Mathematica 15.0.0 for sizes 50 through 110.

| Degree | Before / after elapsed (s) | Before / after retired instructions (M) |
| ---: | ---: | ---: |
| 60 | 0.051 / 0.044 | 213 / 214 |
| 80 | 0.146 / 0.120 | 674 / 521 |
| 100 | 0.356 / 0.274 | 1354 / 1023 |
| 110 | 0.766 / 0.500 | 1819 / 1379 |
| 140 | 1.500 / 0.866 | 3807 / 2863 |

For the original four rungs (60, 80, 100, 110), the A/B instruction fit
fell from **3.53 to 3.07**. The separate fresh checked pair fit was
**3.07 / 3.05** (Verin / Mathematica), compared with the earlier
**3.54 / 3.01**. Including 140, A/B instructions fit **3.38 → 3.06**.
An exact-checked cold A/B spanning 50–140 independently fit **3.28 → 2.95**.

Warmed A/B elapsed slopes fell **4.29 → 3.90** over 60–110 and
**4.13 → 3.64** over 60–140. Wall timing was noisy: for example, two
fresh exact-checked candidate samples at `n=100` differed by more than
6× with instructions within 0.25%. A separate exact-checked cold A/B
fit **2.80 → 2.47** over 50–140. Thus the instruction slope converged;
these wall samples do not establish a reliable relative wall exponent.

## Matched wall and instruction refit

A second experiment timed the same four checked degrees in alternating
control–Mathematica–candidate and candidate–Mathematica–control order.
Each degree had five paired rounds and two timed operations per round;
checks were run separately so a slow exact evaluation would not occupy
or perturb the timing window. Both revisions' exact rational-point
values agree with the original power, and the candidate passed the
independent Mathematica check at all four degrees.

| Degree | Elapsed (s), control / candidate / Mathematica | Instructions (millions), same order |
| ---: | ---: | ---: |
| 60 | 0.074 / 0.079 / 0.153 | 213 / 214 / 661 |
| 80 | 0.265 / 0.218 / 0.525 | 676 / 521 / 1650 |
| 100 | 0.534 / 0.425 / 0.868 | 1353 / 1025 / 3237 |
| 110 | 0.743 / 0.573 / 1.218 | 1811 / 1376 / 4118 |
| **Log–log slope** | **3.78 / 3.26 / 3.34** | **3.52 / 3.07 / 3.04** |

In this matched sample the extra exponent disappeared on elapsed time
and shrank to 0.03 on instructions. That is evidence for fixing the
width transition, not a guarantee about elapsed time under different
loads or an asymptotic bound.
