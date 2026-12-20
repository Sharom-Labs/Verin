# Reduce active basis tails on a coefficient-growth retry

The degree-first attempt is unchanged. During a sugar-first retry, a newly
inserted basis element also reduces the tails of the older active elements.
Their leading monomials do not change. This prevents the older reducers
from repeatedly introducing terms that the new divisor already eliminates.
The coefficients stay exact and the replacements preserve the generated
ideal and standard representations of processed critical pairs.

Three alternating release comparisons with baseline `9944eac6`, using
Mathematica 15.0.0 and three warm measurements per engine per round.
Every comparison matched the complete reduced bases after making their
members monic. The wall times and instructions are medians of the round
medians. `groebner_cyclic` and `groebner_katsura` use graded reverse
lexicographic order.

| System | Baseline instructions | Candidate instructions | Mathematica instructions | Baseline wall | Candidate wall | Mathematica wall |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Cyclic 4 | 621,851 | 612,279 | 4,472,040 | 0.061 ms | 0.111 ms | 0.735 ms |
| Cyclic 5 | 14,978,468 | 14,923,874 | 112,569,888 | 2.268 ms | 2.308 ms | 11.862 ms |
| Cyclic 6 | 40,931,936,652 | 3,277,343,237 | 2,222,641,200 | 3.238 s | 0.232 s | 0.130 s |
| Katsura 4 | 6,761,141 | 6,692,895 | 39,905,828 | 0.491 ms | 0.498 ms | 2.501 ms |
| Katsura 6 | 1,678,366,423 | 1,668,301,145 | 3,111,388,975 | 100.914 ms | 102.726 ms | 260.930 ms |

Cyclic 6 uses 92.0% fewer instructions than the baseline, but still uses
1.475× Mathematica's instructions. The small controls changed by less
than 1.6% in instructions; wall measurements there were load-sensitive.
