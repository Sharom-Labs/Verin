# Reuse integer coefficient storage in sparse reduction

Normal-form reduction owns the working polynomial. Move its noncolliding
integer coefficients directly to the merged row, reusing their limb buffers
for one-limb scaling factors. The ordinary merge still borrows its inputs,
and multi-limb products use the established multiplication routine. No
monomial, pair order, coefficient value, or remainder rule changes.

The Katsura 9 comparison used the release `793a231a` baseline and the
limb-reuse candidate. Each was independently paired with Mathematica
15.0.0, with one sample per engine because each solve takes over a minute.
Both comparisons matched the complete 272-element monic reduced bases.

| Build | Verin instructions | Mathematica instructions | Verin wall | Mathematica wall |
| --- | ---: | ---: | ---: | ---: |
| Baseline | 2,179,959,358,707 | 1,774,040,825,758 | 142.679 s | 125.724 s |
| Limb reuse | 1,118,126,580,137 | 1,774,620,190,336 | 89.997 s | 125.893 s |

The candidate uses 0.630× Mathematica's instructions. At Katsura 6 the
Verin medians across three alternating rounds fell from 1,612,580,975 to
1,150,788,384 instructions (101.260 to 79.215 ms). The cyclic 6 arithmetic
count fell from 3,264,762,918 to 3,175,470,376 instructions; it remains at
1.428× Mathematica and the wall measurements were load-sensitive
(0.232 vs 0.304 s for the two builds; Mathematica on the candidate runs
was 0.160 s). All 30 small-control comparisons matched the complete
reduced bases.
