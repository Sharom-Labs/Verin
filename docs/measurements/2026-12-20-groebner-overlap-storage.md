# Reuse coefficient storage where two Gröbner rows overlap

An overlapping term in a fraction-free sparse merge computes the sum of
two scaled coefficients. For wide integers, consume the left term when
its previous row is no longer needed and reuse an owned magnitude for
the sum. Borrowed inputs and pairs of small coefficients retain the
ordinary path. No reduction order or coefficient arithmetic changed.

Three alternating release rounds against `9e4c4f1f` used three warm
samples per side per round. All 30 comparisons matched the complete
reduced basis from Mathematica 15.0.0. Values are medians of round
medians, with the counter-read floor subtracted.

| System (graded reverse lexicographic) | Before instructions | After instructions | Mathematica instructions | Before wall | After wall | Mathematica wall |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Cyclic 6 | 2,968,169,613 | 2,805,681,996 | 2,224,529,701 | 224.587 ms | 204.464 ms | 140.100 ms |
| Katsura 6 | 1,154,709,343 | 917,864,722 | 3,113,794,693 | 84.850 ms | 67.784 ms | 194.214 ms |

Cyclic 6 saves 5.5% of instructions but still uses 1.261× Mathematica's
count. Katsura 6 saves 20.5%. Cyclic 4 and 5 and Katsura 4 changed by
less than 1.2% in instructions.
