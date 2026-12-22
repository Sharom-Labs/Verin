# A fused four-point base for polynomial transforms

In the balanced 65,537 field, the width-two and width-four transform
stages can be computed together. The forward form produces the same
bit-reversed order as two ordinary stages; the inverse consumes that
order. Only one difference needs a fourth-root multiplication. Folding
the final sums avoids reductions between the stages and a second pass
over the smallest blocks. Longer stages and transform dispatch are
unchanged.

## Isolated GCD checks

Five alternating runs per size compared the previous and four-point
paths. Each process had a five-second watchdog and each pair matched
the full exact divisor and both cofactors. Ratios below are medians of
paired candidate/control values.

| Size | Instruction ratio | Wall ratio |
|---:|---:|---:|
| 9,600 | 1.001 | 0.986 |
| 17,600 | 0.703 | 0.748 |
| 19,200 | 0.714 | 0.746 |
| 21,600 | 0.730 | 0.874 |
| 24,300 | 0.745 | 0.772 |
| 24,900 | 0.746 | 0.747 |

The 9,600 control stays on the packed image. An exploratory cutoff that
selected the new transform earlier still increased instructions at all
eight changed sizes (12,800–16,800); its wall outcomes were mixed. The
packed crossover was therefore left alone.

## Public GCD after the wide-image change

Five alternating fresh processes per build and size measured the public
GCD with caching disabled and a five-second process watchdog. Ratios
below are medians of within-pair ratios; they exclude the one control
process that hit the watchdog at 21,600. Neither packed-path control
changed dispatch. The 9,600 wall result is not accompanied by an
instruction increase; this short call is sensitive to scheduling.

| Size | Completed pairs | Control → candidate instructions (M) | Paired wall ratio |
|---:|---:|---:|---:|
| 9,600 | 5 | 406 → 405 | 1.228 |
| 15,200 | 5 | 876 → 873 | 0.959 |
| 17,600 | 5 | 1,434 → 1,074 | 1.013 |
| 19,200 | 5 | 1,783 → 1,421 | 0.846 |
| 21,600 | 4 | 1,590 → 1,233 | 0.901 |
| 24,300 | 5 | 1,764 → 1,383 | 0.904 |
| 24,900 | 5 | 1,831 → 1,439 | 0.815 |
| 30,000 | 5 | 2,505 → 1,927 | 0.805 |
| 40,000 | 5 | 3,889 → 3,138 | 0.831 |

The transform sizes use 20–25% fewer public instructions. Elapsed gains
are less uniform: the 17,600 median pair remained near parity between
builds, whereas the 30,000 and 40,000 pairs took 19.5% and 16.9% less
wall time, respectively.

Separate correctness runs compared the entire printed GCD at every
size. At 40,000, the first control audit was capped; both audits
completed and matched on the quiet retry. The modular GCD regression
also checks both cofactors over 65,537 on a long Euclidean chain with
coefficients on both sides of the balanced-residue boundary.
