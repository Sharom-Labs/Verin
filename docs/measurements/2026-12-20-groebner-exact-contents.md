# Prepare exact division of wide polynomial content

After finding a polynomial row's integer content, the same divisor is used
for every coefficient. For wide contents, prepare its odd part and the
inverse of its low word once. Exact division determines each quotient word
from the lowest uncancelled word, and accepts the result only if the
residual vanishes. Ordinary division and the extraction roots are unchanged.

Three alternating rounds compared release `396e2575` to the prepared
division, with three warm samples per side per round and Mathematica 15.0.0.
The complete monic reduced bases matched in all 30 comparisons. Numbers are
medians of round medians.

| System (graded reverse lexicographic) | Before instructions | After instructions | Mathematica instructions | Before wall | After wall | Mathematica wall |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Cyclic 6 | 3,176,587,749 | 2,970,635,909 | 2,223,691,337 | 239.969 ms | 226.706 ms | 140.672 ms |
| Katsura 6 | 1,151,078,751 | 1,155,576,715 | 3,114,810,916 | 83.461 ms | 87.948 ms | 193.810 ms |

Cyclic 6 uses 6.5% fewer instructions than the baseline, leaving 1.336×
Mathematica's instruction count. The cyclic 4 and 5 and Katsura 4
instruction controls changed by less than 1.5%.
