# Use centered residues for short division in half-GCD

Half-GCD uses short ordinary divisions between matrix reductions and
switches to a series inverse for long quotients with long divisors.
In the 65,537 transform field, the short divisions can use the same
centered representation as the transforms. The absolute value of a
quotient coefficient or a remainder entry is at most 32,768. Each
multiply-subtract is therefore bounded by `2^30 + 2^15`, fits in a
signed 32-bit word, and folds back into range using `2^16 = -1`
in the field. The leading coefficient still has to be invertible.
Only the native-field short-division branch changes; long reciprocal
products and division at other moduli are unchanged.

## Five-second paired measurements

The control includes multi-block native convolution. Fresh processes
alternated order, with the result cache off. The instruction columns
and within-pair wall ratios use only complete pairs. One centered call
at 40,000 exceeded the process cap.

| Size | Complete pairs | Control → centered (M instructions) | Paired wall ratio |
|---:|---:|---:|---:|
| 9,600 | 5 | 401 → 401 | 1.006 |
| 15,200 | 5 | 867 → 865 | 0.990 |
| 19,200 | 5 | 1,410 → 1,324 | 0.883 |
| 24,900 | 5 | 1,424 → 1,284 | 0.930 |
| 40,000 | 4 | 2,534 → 2,335 | 1.021 |
| 48,000 | 5 | 2,938 → 2,651 | 1.001 |

The isolated exact driver also compared the full divisor and both
cofactors at eight sizes from 9,600 through 52,000. There was no
material instruction change at 9,600 or 15,200. The public instruction
saving at 19,200 was 6%; the median within-pair wall ratio was 0.883.
At 40,000 and 48,000 the instruction saving did not translate to a wall
improvement in this panel.

The 19,200 rung was the largest measured interior wall ratio after
multi-block convolution (1.083 in four exact reference pairs). On the
centered build, three coefficient-exact Mathematica pairs at 19,200
had a median paired ratio of 0.958 (0.547 s versus 0.573 s by engine
medians). Two suspended reference calls did not enter those medians.
At 15,200 the median paired ratio was 1.029 in three exact pairs; at
48,000 it was 0.754 in five exact pairs.

Separate runs matched the complete public GCD at all six paired
sizes. The polynomial and algebra release tests, ignored GCD tests,
scoped Clippy and format checks passed.
