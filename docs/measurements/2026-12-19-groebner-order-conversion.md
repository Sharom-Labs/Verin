# Gröbner order conversion

Lexicographic Buchberger need not construct the whole basis in the
elimination order. For small finite quotients, compute a graded reverse
lexicographic basis first, then use FGLM. When powers of the last variable
span the quotient, solve the dependencies together by fraction-free
elimination; otherwise enumerate target monomials and find dependencies
incrementally. Positive-dimensional ideals and oversized quotients can
still use direct Buchberger.

Czichowski has a different bottleneck. Direct reductions in the requested
order work on high-degree mixed terms, even though there is a univariate
constraint and the other variable occurs only linearly. A diagnostic build
counted 161 graded-lexicographic reduction steps, with coefficients reaching
29,428 bits before removing content. Eliminating the low-degree variable
first, then recomputing in the requested graded order from those generators,
took 71 steps across both orders and peaked at 680 bits. In lex, the
intermediate basis took 16 reduction steps versus 1,736 on the direct path;
FGLM then converted it back to the requested variable order. Both paths use
exact arithmetic. The recorded/cofactor and finite-field paths are unchanged.

## Paired measurements

Verin main `35a36ae3` against `e47b1e0a`, alternating which release binary
ran first, using the `just/mathematica_*.py` harnesses. Parsing and setup in
the sweeps, warm-ups, and output formatting are outside the measured
region. Retired instructions subtract the counter-read floor. The
Mathematica 15.0.0 columns are the stored medians from the December 19
comparison; the kernel was not rerun. Ratios are Verin instructions divided
by Mathematica instructions, so lower is better.

| Workload | Main ms | Changed ms | Mathematica ms | Instruction ratio, main → changed |
|---|---:|---:|---:|---:|
| Katsura lex sweep 2 | 0.0360 | 0.0364 | 0.3975 | 0.113× → 0.113× |
| Katsura lex sweep 3 | 0.5005 | 0.1390 | 1.913 | 0.389× → 0.098× |
| Katsura lex sweep 4 | 991.8 | 1.584 | 12.41 | 97.447× → 0.142× |
| Katsura lex sweep 5 | >12,000 | 46.02 | 98.04 | — → 0.469× |
| Czichowski lex | 19.00 | 0.8543 | 1.520 | 13.629× → 0.587× |
| Czichowski grlex | 30.02 | 0.3602 | 1.299 | 24.632× → 0.298× |

The sweep index is one less than the number of variables. In the standalone
four-variable Katsura workload, lex went from 0.4975 to 0.1268 ms
(Mathematica 1.564 ms), or 0.382× to 0.095× in instructions.

Every paired result matched exactly. The stored comparison with Mathematica
had already checked the completed baselines. For Katsura lex, an independent
exact check also reduced all inputs to zero by the new basis, checked that
the basis was reduced, and matched its quotient dimension to one computed
independently in graded reverse lexicographic order. This proves the two
ideals equal, including at sweep size 5 where the baseline timed out.

## Controls

| Sweep | Size | Main ms | Changed ms | Mathematica ms | Instruction ratio, main → changed |
|---|---:|---:|---:|---:|---:|
| Katsura grevlex | 3 | 0.1128 | 0.1060 | 0.8945 | 0.168× → 0.172× |
| Katsura grevlex | 4 | 0.6991 | 0.7364 | 5.070 | 0.192× → 0.190× |
| Katsura grevlex | 5 | 10.09 | 10.84 | 31.32 | 0.412× → 0.410× |
| Katsura grevlex | 6 | 133.6 | 128.7 | 313.4 | 0.549× → 0.548× |
| Katsura grevlex | 7 | 1,177 | 1,202 | 1,979 | 0.704× → 0.705× |
| Katsura grevlex | 8 | 13,233 | 15,272 | 20,760 | 1.065× → 1.066× |
| Cyclic grevlex | 4 | 0.0494 | 0.0567 | 0.3220 | 0.141× → 0.142× |
| Cyclic grevlex | 5 | 1.178 | 1.175 | 7.537 | 0.133× → 0.133× |
| Cyclic grevlex | 6 | >12,000 | >12,000 | 203.6 | — → — |

Katsura grevlex size 9 has no completed stored Mathematica reference.
There was no repeatable retired-instruction regression among the controls.
In eleven stored Gröbner workloads (including coloring, minimal polynomial
and cyclic examples), the unaffected cases stayed within 1.1% of main in
retired instructions. At Katsura grevlex size 8 the largest wall-time
variation came with an instruction difference of just 0.12%; the existing
instruction gap with Mathematica at this size is unchanged.
