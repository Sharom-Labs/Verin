# Remaining Mathematica gaps by wall time

Verin `47bcdbb4` (`main` at measurement start), release build with the
result cache disabled, versus Wolfram Engine 15.0.0. Both engines ran the
same inputs. Setup, startup, printing and answer checking were outside the
timed region. The workload runner uses one Verin worker. See the
[comparison design](../design/mathematica-comparison.md) for the timing
and hardware-counter boundaries.

All 527 workload IDs and all 198 configured sizes in 28 sweeps were
attempted anew, including those after the ordinary sweep's early-stop point.
Ordinary workloads use three paired rounds of five samples. Workloads with
an earlier median of at least one second use one sample per round. Sweep
sizes use up to three paired rounds, of one or three samples according to
earlier cost. The largest dense and Fateman expansions and the sparse
expansion use integer coordinates in the untimed exact specialization
check; this does not change the timed input.

Sweep limits were 120 s per Mathematica call and 150 s per Verin process
(180 s and 200 s for grevlex Katsura size 9). Due to the large expanded
answers, the untimed Mathematica check for sparse expansion at sizes 14
and 16 could run for up to 420 s. Mathematica workload calls and their
answer checks had separate 60 s limits. Timeouts and failed answer checks
are listed separately and do not get a finite speed ratio.

The loss is the Verin median minus the Mathematica median. The smallest
separation is the fastest Verin sample minus the slowest Mathematica
sample: a conservative observed bound, not a statistical confidence
interval. The instruction ratio is descriptive and never a condition for
ranking. A dash indicates a count at the counter floor. Identical workload
aliases keep separate rows. The table is produced by
`just bench-mathematica wall-report --store RESULTS`.

The rank table uses checks from this paired run. The separate
[matrix parity follow-up](2026-12-20-matrix-workload-parity.md) rechecked
exact determinants and matrix solutions that the original checker did not
accept. Those programs were all faster in Verin in this run, so the
follow-up does not add any ranked gaps.

This is a single engine snapshot. Changes to `main` during the run are not
mixed into its timings. In this snapshot the largest reproducible gap is
sparse expansion at size 14: 13.12 s of wall time although Verin retired
about 70% as many instructions as Mathematica. Size 12 had a positive
median difference, but the sample ranges overlapped. Size 16 had no
completed Verin process within the budget and cannot be ranked.

Screened **527 workloads** and **198 sweep sizes**. 18 above-noise gaps; 660 not slower; 10 positive gaps within noise; 37 unrankable.

A gap ranks only if the fastest Verin sample is slower than the slowest Mathematica sample by more than 2 µs and 2% of the Mathematica median. Rows are sorted by the median difference.

| Rank | Case | Verin ms | Mathematica ms | Lost ms | Instructions V/M | Smallest separation ms |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `expand_sparse[14]` | 33,538.9307 | 20,414.8640 | 13,124.0667 | 0.7011× | 2,917.8490 |
| 2 | `expand_sparse[10]` | 2,346.2670 | 1,436.8280 | 909.4390 | 0.5673× | 312.0928 |
| 3 | `verin:numeric:power_complex_30000` | 301.0289 | 84.0720 | 216.9569 | 3.249× | 166.0408 |
| 4 | `groebner_katsura_lex[6]` | 1,221.9214 | 1,098.0910 | 123.8304 | 0.9608× | 84.3220 |
| 5 | `expand_sparse[8]` | 430.6664 | 317.2180 | 113.4484 | 0.6075× | 70.1350 |
| 6 | `overhead_expand[100000]` | 488.8051 | 393.7560 | 95.0491 | 0.9325× | 63.2585 |
| 7 | `verin:numeric:log_complex_30000` | 109.3292 | 43.3660 | 65.9632 | 2.5× | 52.0915 |
| 8 | `verin:numeric:neighbor_exp_algebraic_30000` | 54.1807 | 16.7060 | 37.4747 | 3.234× | 25.9074 |
| 9 | `verin:numeric:atan_coordinate_30000` | 75.2909 | 42.7380 | 32.5529 | 1.717× | 20.0136 |
| 10 | `expand_sparse[6]` | 67.0190 | 46.3450 | 20.6740 | 0.635× | 17.1807 |
| 11 | `verin:numeric:neighbor_sqrt_complex_30000` | 5.6307 | 1.2330 | 4.3978 | 4.594× | 4.0875 |
| 12 | `verin:numeric:neighbor_cube_root_30000` | 4.7164 | 2.1060 | 2.6104 | 2.166× | 2.3400 |
| 13 | `verin:numeric:power_real_30000` | 5.7249 | 3.1200 | 2.6049 | 1.973× | 2.3097 |
| 14 | `verin:numeric:neighbor_sqrt_real_30000` | 1.7117 | 0.3950 | 1.3167 | 4.548× | 1.1687 |
| 15 | `verin:numeric:neighbor_exp_algebraic_1000` | 0.3001 | 0.1570 | 0.1431 | 1.793× | 0.0721 |
| 16 | `factor_multivariate_lifting` | 0.1042 | 0.0500 | 0.0542 | 2.624× | 0.0129 |
| 17 | `verin:numeric:neighbor_power_real_250` | 0.0404 | 0.0300 | 0.0104 | 1.686× | 0.0031 |
| 18 | `verin:numeric:neighbor_sqrt_complex_1000` | 0.0280 | 0.0230 | 0.0050 | 2.127× | 0.0026 |

### Unrankable cases

| Case | Reason |
|---|---|
| `expand_fateman[30]` | verin error: timeout after 150 s |
| `expand_fateman[35]` | verin error: timeout after 150 s; mathematica timeout: 120.0 |
| `expand_fateman[40]` | verin error: timeout after 150 s; mathematica timeout: 120.0 |
| `expand_sparse[16]` | verin error: timeout after 150 s |
| `groebner_cyclic[7]` | verin error: timeout after 150 s; mathematica timeout: 120.0 |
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
