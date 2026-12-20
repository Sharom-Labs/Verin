# Keep unit-leading divisors during Gröbner tail refresh

A unit-leading row cancels a term without scaling the rest of the left
polynomial. During the coefficient-growth retry, keep such a row rather
than refresh its tail by a nonunit-leading divisor. That optional rewrite
could lose the unit; skipping it keeps the same row and all existing pairs.
All reductions and final interreduction remain exact.

Three alternating release rounds against `80d476e3` used three warm
samples per side per round. All 36 comparisons matched Mathematica
15.0.0 on the complete reduced basis. Values are medians of round medians.

| Cyclic 6 (graded reverse lexicographic) | Retired instructions | Wall time |
| --- | ---: | ---: |
| Before | 2,803,294,285 | 203.865 ms |
| After | 1,560,854,007 | 112.285 ms |
| Mathematica | 2,223,397,107 | 141.926 ms |

Cyclic 6 saves 44.3% of instructions and uses 0.702× Mathematica's
instruction count. Cyclic 4 and 5 and Katsura 4, 6 and 7 were within
1.6% of their baselines in instructions. Both ranked Czichowski orders
still matched Mathematica and remained ahead by instructions and wall time.
