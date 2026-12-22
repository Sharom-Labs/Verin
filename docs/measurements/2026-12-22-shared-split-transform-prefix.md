# Share the short spectrum across split polynomial products

A product too long for one native-field transform can use two linear
convolutions that share their shorter coefficient vector. The larger
transform evaluates that vector at all roots needed by the smaller
one. In bit-reversed order, the shorter spectrum is exactly a prefix
of the larger spectrum: reversing the index bits of a prefix index
selects a frequency divisible by the ratio of the transform lengths.
The shorter operand fits both blocks, so its forward transform is
computed once. Each inverse keeps its own normalization and output
length, and the block products are still added at their original offset.

## Five-second paired comparisons

The control includes the fused four-point base. Five alternating
fresh-process pairs per size ran the public operation with the cache
off. All timed calls completed. These are instruction medians and
medians of within-pair wall ratios.

| Size | Control → candidate (M instructions) | Paired wall ratio |
|---:|---:|---:|
| 9,600 | 402 → 404 | 0.953 |
| 17,600 | 1,067 → 1,057 | 0.890 |
| 19,200 | 1,413 → 1,400 | 1.007 |
| 24,900 | 1,438 → 1,397 | 0.999 |
| 30,000 | 1,923 → 1,854 | 1.067 |
| 32,700 | 2,076 → 2,016 | 1.042 |
| 34,000 | 2,942 → 2,923 | 0.996 |
| 40,000 | 3,122 → 3,072 | 1.212 |

The size-40,000 wall signal did not repeat. A separate panel at each
of 30,000 and 40,000 interleaved eight alternating cross-build pairs
with four same-build pairs. The table shows median candidate/control
ratios; same-build ranges pool measurements from both binaries.
Whole-process cycles include parsing and are not a GCD-only counter.

| Size | Wall ratio | Same-build wall range | Instruction ratio | Whole-process cycle ratio |
|---:|---:|---:|---:|---:|
| 30,000 | 0.984 | 0.617–1.091 | 0.967 | 0.999 |
| 40,000 | 1.003 | 0.358–3.710 | 0.986 | 0.996 |

The repeat supports a small instruction saving, not an elapsed gain
or regression. Isolated polynomial drivers matched the full exact
GCD and both cofactors at every tested size from 19,200 to 48,000.
An alternative that split the matrix products themselves saved about
3% of isolated instructions at 24,900, but none at 34,000, 40,000 or
48,000; it was not retained.

Separate public runs matched the complete printed divisor at all eight
sizes. The slow integer GCD test also covers a wider unequal-degree
pair and checks the divisor and both exact signed cofactors.
