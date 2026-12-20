# Katsura solve: exact coordinates in a shared projection

When a lexicographic Gröbner basis is in shape position, the last variable
specifies the other variables by rational polynomials. For high-degree
projections, complex coordinates retain those polynomial expressions in the
same indexed root instead of independently finding and isolating a minimal
polynomial for each coordinate. Coordinates with restricted domains retain
algebraic simplification. This preserves exact values but can make serialized
answers larger because the printer repeats the root expression.

## Paired measurements

Release Verin against Mathematica 15.0.0 using the Katsura sweep inputs and
retired-instruction counters from `just bench-mathematica`. Three rounds,
with three warm measured calls per engine per point, alternating the Verin
baseline (`61d546d4`) and candidate order. The table gives medians of the
round medians. At every point, a one-to-one comparison matched the entire
sets of tuples at 30 digits with tolerance `10^-20`, after matching indexed
roots to Verin's root ordering.

| Size | Baseline instructions | Candidate instructions | Mathematica instructions | Baseline wall | Candidate wall | Mathematica wall |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 2,361,497 | 2,370,100 | 23,443,809 | 0.203 ms | 0.201 ms | 2.404 ms |
| 3 | 158,326,530 | 14,428,564 | 70,091,848 | 13.348 ms | 1.085 ms | 6.024 ms |
| 4 | 11,198,618,564 | 90,122,028 | 330,789,964 | 869.924 ms | 7.087 ms | 24.621 ms |
