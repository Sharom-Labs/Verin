# Retired instructions in fraction-free matrix elimination

Polynomial entries in Gaussian integers repeatedly divide coefficients by
one leading coefficient. The division now reuses that coefficient's
conjugate and norm. Small Gaussian products stay in fixed-width arithmetic
when all intermediate values fit, and exact integer division checks the
quotient with a multiplication rather than a second division. If a
Gauss–Jordan elimination has no free columns before its current pivot,
its previous pivot block is already diagonal. Update that diagonal
without multiplying polynomials and then dividing the same factor out.

Paired release runs against `9205081e`, with five process pairs and five
measurements per process. Only CAS work is counted; no reference engine
was rerun. The matched A/A comparison had a median absolute log ratio of
0.0029. All 25 answers remained correct; eight instruction counts fell
beyond the noise floor and 17 stayed within it.

| Workload | Before | After | Change |
| --- | ---: | ---: | ---: |
| `TimeCoFactorMatrix.time_D[0]` | 91,343,183 | 64,455,893 | −29.44% |
| `TimeRREF.time_D[0]` | 10,285,122 | 8,368,410 | −18.64% |
| `TimePow4.time_C[0]` | 1,163,424 | 1,076,256 | −7.49% |
