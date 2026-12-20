# Live replay of the nine previously unsuccessful sweeps

All nine answer checks passed in a fresh paired replay using Wolfram Engine 15.0.0 and a release build of Verin (`2be92b70`, with the packed expansion, primitive lexicographic output, and exact integer point checker). The result cache was off. Parsing, setup, printing, and verification were outside the timed region. Each row used the same case-specific limits as the earlier reconciliation campaign. The Verin retired instruction count subtracts the median counter-read floor.

| Sweep and size | Verin ms | Mathematica ms | Verin instructions | Mathematica instructions | Ratio |
|---|---:|---:|---:|---:|---:|
| Sparse expansion 14 | 12,523.213 | 15,434.563 | 86,275,797,610 | 310,417,335,129 | 0.27793× |
| Swinnerton–Dyer factorization 6 | 7.684 | 8.340 | 89,692,464 | 133,682,488 | 0.67094× |
| Cyclic grevlex Gröbner 6 | 110.365 | 148.753 | 1,554,571,621 | 2,224,551,461 | 0.69882× |
| Katsura grevlex Gröbner 9 | 77,531.393 | 130,882.936 | 959,213,510,975 | 1,774,896,093,464 | 0.54043× |
| Katsura lex Gröbner 5 | 21.179 | 79.941 | 268,527,870 | 1,250,487,454 | 0.21474× |
| Integrate log power 80 | 0.217 | 344.599 | 3,259,785 | 4,151,086,880 | 0.00079× |
| Integrate log power 160 | 0.604 | 3,745.925 | 7,433,537 | 49,594,543,712 | 0.00015× |
| Integrate log power 320 | 1.116 | 67,954.739 | 14,647,041 | 1,012,243,897,705 | 0.00001× |
| Katsura solve 3 | 0.744 | 5.316 | 9,869,491 | 69,986,916 | 0.14102× |

Sparse expansion agreed at the exact integer point. The factorization had the same factor degrees and multiplicities and both whole products reconstructed the input. All three normalized Gröbner bases matched in full (45, 272 and 6 polynomials). The three antiderivatives passed exact derivative checks on the positive real domain on both sides. The solver's complete sets agreed after exact algebraic-number reduction.

The four slow cases (sparse expansion, grevlex Katsura, and logarithm powers 160 and 320) used one cold sample per side. The other cases report medians of three samples. Every Verin wall observation was below its paired Mathematica observations; the single-sample rows do not establish variability across runs. In particular, Mathematica's 130.883 s on grevlex Katsura is from the previously raised-budget replay, not a result within the original 120 s measurement cap.
