# Copy unopposed runs in sparse Gröbner reduction

Sparse reduction merges two descending monomial streams. Between two
shifted terms from the right stream, any run of strictly larger left
monomials needs only coefficient scaling. Copy the exponent rows in one
block and, if there is no scaling, copy the coefficients in one block too.
The merge looks ahead for a long run before using exponential and binary
search to find its end. Equal monomials still use exact coefficient
addition. These changes do not alter reducer or critical-pair selection.

A checked release pair at Katsura 9 compared baseline `45d81a0c` with the
block merge and Mathematica 15.0.0. One sample per executable and reference,
in the same counter harness, because each solve takes more than a minute.
Both Verin answers agreed with the entire 272-element reduced basis from
Mathematica once monic. These wall times are single samples, not medians.

| Build | Verin instructions | Mathematica instructions | Verin wall | Mathematica wall |
| --- | ---: | ---: | ---: | ---: |
| Baseline | 2,457,539,195,313 | 1,773,917,576,389 | 159.379 s | 115.215 s |
| Block merge | 2,179,959,358,707 | 1,774,040,825,758 | 142.679 s | 125.724 s |

This saves 11.3% of Verin's instructions; the candidate remains at 1.229×
Mathematica. In an additional single-run comparison, Katsura 6 and 8 were
3.4% and 8.3% lower in instructions; cyclic 6 was within 0.4%. The full
Verin outputs matched byte for byte on those controls.
