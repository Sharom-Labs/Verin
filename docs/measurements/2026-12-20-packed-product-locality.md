# Locality in wide integer expansion

Packed lexicographic multiplication used sorted partial products and a heap merge even when many term pairs contributed to the same monomial. For large products with bounded low exponent fields, split packed keys at a field boundary. Prefix sums define disjoint output bands; each band accumulates into a reusable table and emits its nonzero terms once in lexicographic order. This avoids sorting term pairs and merging partial coefficients. The path is bounded by table size and group count, proves that all intermediate coefficient sums fit in `i128`, and falls back for unsuitable inputs or limited scratch space.

Rebuilding a wide sum was also expensive: the sort followed pointers to coefficient objects. When the standard scalar builder can prove that coefficient and factor keys fit, it sorts inline keys instead. Unpackable values and nonstandard construction still use the ordinary builder.

## Sparse sweep

Release builds with the result cache off. Verin entries below are single cold samples of the measured operation, excluding input setup, printing and verification. Instructions subtract the median counter floor. `a5c3b682` is the engine baseline; the subsequent changes through `9029a9b5` affect only the comparison and its documentation. Mathematica 15.0.0 values are the stored checked comparison through size 14. Size 16 uses the later stored Mathematica reading from a sweep where its Verin counterpart timed out, so it is a provisional clock comparison rather than an earlier checked pair.

| Size | Baseline Verin ms | Verin ms | Verin instructions | Mathematica ms | Mathematica instructions | Instruction ratio |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 0.210 | 0.196 | 2,208,011 | 0.328 | 3,230,897 | 0.683× |
| 4 | 4.755 | 4.243 | 55,088,000 | 5.288 | 85,286,241 | 0.646× |
| 6 | 57.600 | 48.549 | 529,736,797 | 49.779 | 1,017,021,002 | 0.521× |
| 8 | 363.070 | 303.425 | 2,936,441,161 | 307.720 | 6,454,564,628 | 0.455× |
| 10 | 1,681.168 | 1,184.699 | 10,930,940,999 | 1,360.347 | 27,494,715,734 | 0.398× |
| 12 | 6,081.067 | 3,931.422 | 33,467,385,699 | 6,898.910 | 98,216,546,542 | 0.341× |
| 14 | 21,475.026 | 11,857.829 | 91,926,353,778 | 14,496.413 | 308,970,888,218 | 0.298× |
| 16 | prior timeout | 37,208.024 | 220,783,021,828 | 39,097.380 | 844,694,541,826 | 0.261× |

All eight outputs agreed with exact integer evaluation of the original input product. At size 16, the check used a separate streaming exact evaluation of the expanded sum, avoiding a second large expression graph during verification. A separate timed run at that size took 41,956 ms; the wall lead there is not conclusive. Against the later stored Mathematica medians at sizes 2, 4, 6 and 8 (0.190, 3.930, 43.749 and 292.539 ms), small clock gaps remain possible; independent clock samples under load are not an equivalence check. No Mathematica calls were made for this change.

The largest repeatable gains are at the wide sizes: size 14 uses 46% of the baseline Verin instructions. Control runs showed Fateman expansion at size 16 also benefited (722 to 188 ms, 10.06 to 2.69 billion instructions). Dense expansion at 100–200 used about 1% more instructions in the control runs and was still ahead of the available Mathematica times. Gröbner Katsura 8 and lexical Katsura 6 controls were within 0.2% in instructions; this change does not address the remaining lexical Katsura clock gap.

Verification: 251 regular and 46 slow tests in `verin-polynomials` and `verin-algebra`, and Clippy on those crates and their targets. The slow tests compare spaced-exponent products with the independent schoolbook product across worker counts and compare the canonical result of a wide signed expansion with its written sum.
