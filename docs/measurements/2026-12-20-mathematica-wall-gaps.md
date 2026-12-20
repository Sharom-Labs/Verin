# Remaining Mathematica gaps by wall time

This run starts from Verin `1f660359` (`main` at measurement start) and
uses Wolfram Engine 15.0.0. Both engines ran the same workload and sweep
inputs, with Verin in release mode and the result cache disabled. Setup,
startup, printing, and answer checking are outside the timed region. The
workload runner uses one Verin worker. See the [comparison design](../design/mathematica-comparison.md)
for the timing and counter boundaries.

Re-measured all 527 workload IDs and attempted all 198 configured sizes in
28 sweeps, including sizes past the normal early-stop point. Used up to three
paired rounds per case. Ordinary workloads use five samples per round;
workloads with an earlier median of at least one second use one. Sweep
sizes use one or three samples per round, according to the earlier cost.
For the largest dense expansion, the larger Fateman expansions, and the
sparse expansion, the untimed exact specialization uses integer coordinates.
The sweep limits were 120 s per Mathematica call and 150 s per Verin
process; Mathematica workload calls and answer checks have separate 60 s
limits. A timeout or failed answer check is listed separately, not treated
as an elapsed-time sample or a finite speed ratio.

The loss column subtracts the Mathematica median from the Verin median.
The separation column subtracts the slowest Mathematica sample from the
fastest Verin sample; it is the conservative lower bound across the samples,
not a statistical confidence interval. Identical workload aliases still get
separate rows. The instruction ratio is shown separately and is never a
condition for ranking. A dash denotes an instruction count at the counter
floor. The Markdown table is produced by `just bench-mathematica wall-report --store RESULTS`.

`main` advanced during the run. This is a single engine snapshot, not a mix
of measurements from different revisions. The later
[sweep reconciliation](2026-12-20-sweep-timeout-reconciliation.md) records
changes to the Gröbner and polynomial-solving cases on the newer engine.

`expand_sparse[14]` is not a confirmed gap. The first run measured
21,554 ms versus 14,663 ms but did not pass every answer check. The
checked repeat measured 29,459 ms versus 83,757 ms, despite similar
instruction counts. That swing in wall time is too large to infer a
reliable ordering for that size.

Screened **527 workloads** and **198 sweep sizes**. 34 above-noise gaps; 636 not slower; 14 positive gaps within noise; 41 unrankable.

A gap ranks only if the fastest Verin sample is slower than the slowest Mathematica sample by more than 2 µs and 2% of the Mathematica median. Rows are sorted by the median difference.

| Rank | Case | Verin ms | Mathematica ms | Lost ms | Instructions V/M | Smallest separation ms |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `groebner_katsura_lex[6]` | 4,677.5489 | 951.9380 | 3,725.6109 | 4.472× | 3,410.8358 |
| 2 | `expand_sparse[12]` | 6,290.6605 | 4,750.5540 | 1,540.1065 | 0.5582× | 1,242.2693 |
| 3 | `expand_sparse[10]` | 1,742.8265 | 1,319.6010 | 423.2255 | 0.5737× | 367.9607 |
| 4 | `verin:numeric:power_complex_30000` | 288.5648 | 91.7160 | 196.8488 | 3.163× | 158.9016 |
| 5 | `verin:numeric:asin_complex_30000` | 217.2299 | 73.7020 | 143.5279 | 2.896× | 126.2858 |
| 6 | `expand_sparse[8]` | 370.2890 | 292.5390 | 77.7500 | 0.6086× | 44.4920 |
| 7 | `verin:numeric:log_complex_30000` | 113.8503 | 44.0820 | 69.7683 | 2.436× | 41.4030 |
| 8 | `verin:numeric:atan_complex_30000` | 109.7838 | 49.3480 | 60.4358 | 2.115× | 57.8124 |
| 9 | `verin:numeric:neighbor_exp_algebraic_30000` | 50.9436 | 16.9260 | 34.0176 | 3.151× | 30.4624 |
| 10 | `verin:numeric:atan_coordinate_30000` | 78.3308 | 45.2120 | 33.1188 | 1.672× | 21.2140 |
| 11 | `verin:numeric:neighbor_sqrt_complex_30000` | 6.0281 | 1.4240 | 4.6041 | 4.458× | 4.3199 |
| 12 | `verin:numeric:power_real_30000` | 6.0590 | 3.4030 | 2.6560 | 1.907× | 2.1567 |
| 13 | `verin:numeric:neighbor_cube_root_30000` | 4.9859 | 2.4570 | 2.5289 | 2.109× | 2.4208 |
| 14 | `verin:numeric:neighbor_sqrt_real_30000` | 1.7903 | 0.4270 | 1.3633 | 4.415× | 1.3097 |
| 15 | `verin:integrate:osr-weighted-inverse-wave` | 2.1058 | 1.4180 | 0.6877 | 1.833× | 0.3668 |
| 16 | `overhead_expand[1000]` | 4.1929 | 3.6340 | 0.5589 | 1.043× | 0.1406 |
| 17 | `expand_sparse[4]` | 4.2397 | 3.9300 | 0.3097 | 0.7382× | 0.1643 |
| 18 | `verin:numeric:atan_coordinate_1000` | 0.5833 | 0.3410 | 0.2423 | 1.152× | 0.1081 |
| 19 | `verin:numeric:neighbor_exp_algebraic_1000` | 0.2787 | 0.1630 | 0.1157 | 1.8× | 0.0850 |
| 20 | `sympy-bench:benchmarks.polys:TimeGCD_GaussInt.time_op[0]` | 0.1762 | 0.1090 | 0.0672 | 1.755× | 0.0316 |
| 21 | `sympy-bench:benchmarks.polys:TimeGCD_GaussInt.time_op[1]` | 0.1762 | 0.1090 | 0.0672 | 1.755× | 0.0316 |
| 22 | `sympy-bench:benchmarks.polys:TimeGCD_GaussInt.time_op[2]` | 0.1762 | 0.1090 | 0.0672 | 1.755× | 0.0316 |
| 23 | `sympy-bench:benchmarks.polys:TimeGCD_GaussInt.time_op[6]` | 0.1763 | 0.1110 | 0.0653 | 1.756× | 0.0208 |
| 24 | `sympy-bench:benchmarks.polys:TimeGCD_GaussInt.time_op[7]` | 0.1763 | 0.1110 | 0.0653 | 1.756× | 0.0208 |
| 25 | `sympy-bench:benchmarks.polys:TimeGCD_GaussInt.time_op[8]` | 0.1763 | 0.1110 | 0.0653 | 1.756× | 0.0208 |
| 26 | `sympy-bench:benchmarks.polys:TimeGCD_LinearDenseQuadraticGCD.time_op[6]` | 0.1260 | 0.0630 | 0.0630 | 1.913× | 0.0199 |
| 27 | `sympy-bench:benchmarks.polys:TimeGCD_LinearDenseQuadraticGCD.time_op[7]` | 0.1260 | 0.0630 | 0.0630 | 1.913× | 0.0199 |
| 28 | `sympy-bench:benchmarks.polys:TimeGCD_LinearDenseQuadraticGCD.time_op[8]` | 0.1260 | 0.0630 | 0.0630 | 1.913× | 0.0199 |
| 29 | `factor_multivariate_lifting` | 0.1124 | 0.0510 | 0.0614 | 2.602× | 0.0370 |
| 30 | `sympy-bench:slow_benchmarks.matrices:TimeInvADJ.time_D[0]` | 0.2318 | 0.1810 | 0.0508 | 1.306× | 0.0221 |
| 31 | `sympy-bench:slow_benchmarks.matrices:TimeInvCH.time_D[0]` | 0.2318 | 0.1810 | 0.0508 | 1.306× | 0.0221 |
| 32 | `sympy-bench:slow_benchmarks.matrices:TimeInvGE.time_D[0]` | 0.2318 | 0.1810 | 0.0508 | 1.306× | 0.0221 |
| 33 | `sympy-bench:slow_benchmarks.matrices:TimeInvLDL.time_D[0]` | 0.2318 | 0.1810 | 0.0508 | 1.306× | 0.0221 |
| 34 | `sympy-bench:slow_benchmarks.matrices:TimeInvLU.time_D[0]` | 0.2318 | 0.1810 | 0.0508 | 1.306× | 0.0221 |

### Unrankable cases

| Case | Reason |
|---|---|
| `expand_fateman[30]` | verin error: timeout after 150 s |
| `expand_fateman[35]` | verin error: timeout after 150 s; mathematica timeout: 120.0 |
| `expand_fateman[40]` | verin error: timeout after 150 s; mathematica timeout: 120.0 |
| `expand_sparse[16]` | verin error: timeout after 150 s |
| `groebner_cyclic[6]` | verin error: timeout after 150 s |
| `groebner_cyclic[7]` | verin error: timeout after 150 s; mathematica timeout: 120.0 |
| `groebner_katsura[9]` | verin error: timeout after 150 s; mathematica timeout: 120.0 |
| `solve_katsura[3]` | verin error: timeout after 150 s |
| `solve_katsura[4]` | not all answer checks passed; recorded detail: method call at 30: 'parse("root((t \u21a6 -555916787712' |
| `sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateSymbolicQuadratic.time_rational_quadratic[0]` | not all answer checks passed; recorded detail: expected the two exceptional branches and both log guards |
| `sympy-bench:benchmarks.solve:TimeMatrixSolve.time_solve[0]` | not all answer checks passed; recorded detail: {(a12*a21*b00 - a11*a22*b00 - a02*a21*b10 + a01*a22*b10 + a02*a11*b20 - a01*a12*b20)/(a02*a11*a20 - a01*a12*a20 - |
| `sympy-bench:benchmarks.solve:TimeMatrixSolve.time_solve[1]` | not all answer checks passed; recorded detail: {(a12*a21*b00 - a11*a22*b00 - a02*a21*b10 + a01*a22*b10 + a02*a11*b20 - a01*a12*b20)/(a02*a11*a20 - a01*a12*a20 - |
| `sympy-bench:benchmarks.solve:TimeMatrixSolve.time_solve[2]` | not all answer checks passed; recorded detail: {(a12*a21*b00 - a11*a22*b00 - a02*a21*b10 + a01*a22*b10 + a02*a11*b20 - a01*a12*b20)/(a02*a11*a20 - a01*a12*a20 - |
| `sympy-bench:benchmarks.solve:TimeMatrixSolve.time_solve_sym[0]` | not all answer checks passed; recorded detail: {(a12^2*b00 - a11*a22*b00 - a02*a12*b10 + a01*a22*b10 + a02*a11*b20 - a01*a12*b20)/(a02^2*a11 - 2*a01*a02*a12 + a |
| `sympy-bench:benchmarks.solve:TimeMatrixSolve.time_solve_sym[1]` | not all answer checks passed; recorded detail: {(a12^2*b00 - a11*a22*b00 - a02*a12*b10 + a01*a22*b10 + a02*a11*b20 - a01*a12*b20)/(a02^2*a11 - 2*a01*a02*a12 + a |
| `sympy-bench:benchmarks.solve:TimeMatrixSolve.time_solve_sym[2]` | not all answer checks passed; recorded detail: {(a12^2*b00 - a11*a22*b00 - a02*a12*b10 + a01*a22*b10 + a02*a11*b20 - a01*a12*b20)/(a02^2*a11 - 2*a01*a02*a12 + a |
| `sympy-bench:benchmarks.solve:TimeMatrixSolve2.time_LDLsolve[0]` | not all answer checks passed; recorded detail: {(a12^2*b00 - a11*a22*b00 - a02*a12*b10 + a01*a22*b10 + a02*a11*b20 - a01*a12*b20)/(a02^2*a11 - 2*a01*a02*a12 + a |
| `sympy-bench:benchmarks.solve:TimeMatrixSolve2.time_cholesky_solve[0]` | not all answer checks passed; recorded detail: {(a12^2*b00 - a11*a22*b00 - a02*a12*b10 + a01*a22*b10 + a02*a11*b20 - a01*a12*b20)/(a02^2*a11 - 2*a01*a02*a12 + a |
| `sympy-bench:benchmarks.solve:TimeMatrixSolve2.time_lusolve[0]` | not all answer checks passed; recorded detail: {(a12*a21*b00 - a11*a22*b00 - a02*a21*b10 + a01*a22*b10 + a02*a11*b20 - a01*a12*b20)/(a02*a11*a20 - a01*a12*a20 - |
| `sympy-bench:slow_benchmarks.matrices:TimeCharPoly.time_D[0]` | not all answer checks passed; recorded detail: (-2*(177 + 128*lambda + 1369*y)*((-147839283200 + 52053401600*I) - (374705414144 - 277215797248*I)*lambda + (1665 |
| `sympy-bench:slow_benchmarks.matrices:TimeCholeskySolve.time_A[0]` | not all answer checks passed; recorded detail: {(1 + 2*x + x^2)/(4*x + 4*x^2), (-1 + x^2)/(4*x + 4*x^2), (1 + 2*x + x^2)/(4*x + 4*x^2), (4*x)/(4*x + 4*x^2)} |
| `sympy-bench:slow_benchmarks.matrices:TimeCholeskySolve.time_B[0]` | not all answer checks passed; recorded detail: {(-4086 - 587*x - 38*x^2 - x^3)/(3888 + 360*x + 8*x^2), (3888 + 558*x + 37*x^2 + x^3)/(3888 + 360*x + 8*x^2), (-3 |
| `sympy-bench:slow_benchmarks.matrices:TimeCholeskySolve.time_C[0]` | not all answer checks passed; recorded detail: {-32549314808672/3306971225785 - (17397006745216*I)/3306971225785, 67439348256/3306971225785 - (9167503335872*I)/ |
| `sympy-bench:slow_benchmarks.matrices:TimeCholeskySolve.time_D[0]` | not all answer checks passed; recorded detail: {((-16 + 16*I)*((186382 + 308863*I) + (978835 + 490102*I)*x - (31378 + 128758*I)*y))/((177 + 1369*x)*((5402 - 882 |
| `sympy-bench:slow_benchmarks.matrices:TimeCoFactor.time_D[0]` | not all answer checks passed; recorded detail: ((3620387770880 + 24136105005920*I) - (25634727431552 + 18882864375680*I)*x + (24467428041408 + 1352903534080*I)* |
| `sympy-bench:slow_benchmarks.matrices:TimeDetBareiss.time_D[0]` | not all answer checks passed; recorded detail: ((-31579391037440 - 741808024999936*I) + (1483158968963072 - 765191428416512*I)*x - (1912743967047680 - 182615621 |
| `sympy-bench:slow_benchmarks.matrices:TimeDetBerkowitz.time_D[0]` | not all answer checks passed; recorded detail: ((-31579391037440 - 741808024999936*I) + (1483158968963072 - 765191428416512*I)*x - (1912743967047680 - 182615621 |
| `sympy-bench:slow_benchmarks.matrices:TimeDetLU.time_D[0]` | not all answer checks passed; recorded detail: ((-31579391037440 - 741808024999936*I) + (1483158968963072 - 765191428416512*I)*x - (1912743967047680 - 182615621 |
| `sympy-bench:slow_benchmarks.matrices:TimeGaussJordanSolve.time_A[0]` | not all answer checks passed; recorded detail: {(1 + 2*x + x^2)/(4*x + 4*x^2), (-1 + x^2)/(4*x + 4*x^2), (1 + 2*x + x^2)/(4*x + 4*x^2), (4*x)/(4*x + 4*x^2)} |
| `sympy-bench:slow_benchmarks.matrices:TimeGaussJordanSolve.time_B[0]` | not all answer checks passed; recorded detail: {(-4086 - 587*x - 38*x^2 - x^3)/(3888 + 360*x + 8*x^2), (3888 + 558*x + 37*x^2 + x^3)/(3888 + 360*x + 8*x^2), (-3 |
| `sympy-bench:slow_benchmarks.matrices:TimeGaussJordanSolve.time_C[0]` | not all answer checks passed; recorded detail: {-32549314808672/3306971225785 - (17397006745216*I)/3306971225785, 67439348256/3306971225785 - (9167503335872*I)/ |
| `sympy-bench:slow_benchmarks.matrices:TimeGaussJordanSolve.time_D[0]` | not all answer checks passed; recorded detail: {((-16 + 16*I)*((186382 + 308863*I) + (978835 + 490102*I)*x - (31378 + 128758*I)*y))/((177 + 1369*x)*((5402 - 882 |
| `sympy-bench:slow_benchmarks.matrices:TimeLDLsolve.time_A[0]` | not all answer checks passed; recorded detail: {(1 + 2*x + x^2)/(4*x + 4*x^2), (-1 + x^2)/(4*x + 4*x^2), (1 + 2*x + x^2)/(4*x + 4*x^2), (4*x)/(4*x + 4*x^2)} |
| `sympy-bench:slow_benchmarks.matrices:TimeLDLsolve.time_B[0]` | not all answer checks passed; recorded detail: {(-4086 - 587*x - 38*x^2 - x^3)/(3888 + 360*x + 8*x^2), (3888 + 558*x + 37*x^2 + x^3)/(3888 + 360*x + 8*x^2), (-3 |
| `sympy-bench:slow_benchmarks.matrices:TimeLDLsolve.time_C[0]` | not all answer checks passed; recorded detail: {-32549314808672/3306971225785 - (17397006745216*I)/3306971225785, 67439348256/3306971225785 - (9167503335872*I)/ |
| `sympy-bench:slow_benchmarks.matrices:TimeLDLsolve.time_D[0]` | not all answer checks passed; recorded detail: {((-16 + 16*I)*((186382 + 308863*I) + (978835 + 490102*I)*x - (31378 + 128758*I)*y))/((177 + 1369*x)*((5402 - 882 |
| `sympy-bench:slow_benchmarks.matrices:TimeLUsolve.time_A[0]` | not all answer checks passed; recorded detail: {(1 + 2*x + x^2)/(4*x + 4*x^2), (-1 + x^2)/(4*x + 4*x^2), (1 + 2*x + x^2)/(4*x + 4*x^2), (4*x)/(4*x + 4*x^2)} |
| `sympy-bench:slow_benchmarks.matrices:TimeLUsolve.time_B[0]` | not all answer checks passed; recorded detail: {(-4086 - 587*x - 38*x^2 - x^3)/(3888 + 360*x + 8*x^2), (3888 + 558*x + 37*x^2 + x^3)/(3888 + 360*x + 8*x^2), (-3 |
| `sympy-bench:slow_benchmarks.matrices:TimeLUsolve.time_C[0]` | not all answer checks passed; recorded detail: {-32549314808672/3306971225785 - (17397006745216*I)/3306971225785, 67439348256/3306971225785 - (9167503335872*I)/ |
| `sympy-bench:slow_benchmarks.matrices:TimeLUsolve.time_D[0]` | not all answer checks passed; recorded detail: {((-16 + 16*I)*((186382 + 308863*I) + (978835 + 490102*I)*x - (31378 + 128758*I)*y))/((177 + 1369*x)*((5402 - 882 |
| `verin:integrate:osr-inverse-wave` | verin error: Error { kind: Internal, message: "the primitive for artanh(tanh(2+x))^4 is incomplete or did not pass differentiation" } |
