# Keep wide polynomial products in the native GCD field

A product that outgrows the one- and two-transform cases can stay in
its coefficient field. Split both operands into blocks of 32,768
coefficients, so each block pair fits a 65,536-point linear convolution.
Transform each block once. For output offset `k * 32768`, add products
from block pairs whose indexes sum to `k`, then take one inverse for
the whole sum. Add the resulting coefficients at that offset, reducing
any overlap in the field. For a short last block the inverse may use a
shorter transform: its frequencies are a prefix of each bit-reversed
spectrum. The inverse normalization uses that shorter length.

The overlap path is bounded at four blocks per operand, so at most
four centered products accumulate at each frequency. It is used after
the existing single and split transform paths, only if the longer
operand exceeds 65,536 coefficients and the shorter has at least
8,192. The ordinary CRT and exact packing fallbacks are unchanged.

## Five-second comparisons

The control includes the shared short spectrum in split products.
The isolated driver compared every coefficient of the integer divisor
and both exact cofactors at sizes 32,700, 34,000, 40,000, 48,000,
52,000 and 64,000. At 40,000 and 48,000 it used about 20% and 44%
fewer instructions. The initial experiment that required *both*
operands to exceed 32,768 changed instructions by less than 1% on
those cases: the useful products often have only one very long operand.

Public GCD calls used the same expanded dense inputs, alternated
control/candidate order in fresh processes and disabled the result
cache. Table entries are medians of completed pairs only. The size
32,700 operands lie below the new route's long-operand bound; its
small instruction difference is not a saving from the new route.

| Size | Complete pairs | Control → candidate (M instructions) | Candidate/control paired wall ratio |
|---:|---:|---:|---:|
| 9,600 | 5 | 405 → 403 | 1.073 |
| 24,900 | 5 | 1,406 → 1,426 | 0.949 |
| 32,700 | 5 | 2,006 → 2,059 | 1.178 |
| 34,000 | 5 | 2,914 → 2,364 | 0.724 |
| 40,000 | 5 | 3,077 → 2,541 | 0.835 |
| 48,000 | 4 | 4,817 → 2,947 | 0.637 |
| 52,000 | 4 | 4,873 → 3,086 | 0.632 |

An interleaved repeat used eight alternating cross-build pairs at
both 32,700 and 40,000, plus same-build controls. At 40,000 the median
paired wall ratio was 0.775 and the instruction ratio was 0.825. At
32,700 they were 1.138 and 1.023, respectively; the wall ratio was
inside the 1.002–1.546 range of four same-build ratios. Whole-process
cycles at both sizes include input handling and are not GCD-only.

A separate exact audit matched the complete public GCD output at all
seven table sizes. The algebra and polynomial release suites, ignored
polynomial GCD cases, and Clippy for both crates passed.
