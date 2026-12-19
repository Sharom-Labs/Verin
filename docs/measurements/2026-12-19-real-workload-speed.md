# Retired instructions on the real workload suite

The comparison runs only records from the SymPy benchmark suite and test
corpus and the Rubi pointers. It counts retired instructions in the CAS
region, excluding startup, workload setup and answer checking. Using
the same harness for both builds, process pairs alternate their order.

The ranking covers 460 workloads, of which 453 have verified answers
on both builds. The target list is the union of the 20 most expensive
verified answers and every verified answer slower than a stored reference,
across the initial and the subsequent expanded-corpus rankings. Reference engines were not
rerun.

The paired comparison used 3 process pairs with
3 measured runs per process. The matching A/A run
used 3 pairs with 3 runs each;
its median absolute log ratio was 0.0056.
At the per-workload A/A noise floor, all 29 target workloads used
fewer instructions, with no confirmed slowdown across the full suite.

| Workload | Before | After | Change | Stored symrs | Stored SymPy |
| --- | ---: | ---: | ---: | ---: | ---: |
| `TimePow16.time_D[0]` | 5,664,438,008 | 4,559,895,927 | -19.50% | 34,557,212,189 | — |
| `test_benchmark_czichowski[grlex]` | 3,230,008,916 | 2,558,612,459 | -20.79% | 4,421,253,388 | — |
| `test_benchmark_czichowski[lex]` | 419,491,534 | 266,220,014 | -36.54% | 1,513,077,228 | — |
| `TimeMatrixSolvePyDyFast.time_LUsolve[2]` | 153,114,430 | 66,407,875 | -56.63% | 5,285,217 | 152,776,097 |
| `TimeCoFactorMatrix.time_D[0]` | 91,133,942 | 63,125,066 | -30.73% | 114,101,521 | 13,855,595,516 |
| `test_gruntz_evaluation` | 82,548,255 | 74,678,152 | -9.53% | 1,378,032,771 | 34,872,442,491 |
| `TimeManualIntegrateSymbolicQuadratic.time_linear_over_sqrt_quadratic[0]` | 56,037,184 | 41,699,464 | -25.59% | — | — |
| `rubi:Bondarenko:9` | 47,816,158 | 38,800,270 | -18.86% | — | — |
| `TimeManualIntegrateNestedRadical.time_sqrt_fractional_linear[0]` | 46,514,905 | 37,992,018 | -18.32% | — | — |
| `TimeManualIntegrateNestedRadical.time_nested_sqrt[0]` | 41,118,949 | 36,594,863 | -11.00% | — | — |
| `TimeManualIntegrateSymbolicQuadratic.time_sqrt_quadratic[0]` | 40,244,738 | 32,151,437 | -20.11% | — | — |
| `rubi:Bondarenko:11` | 39,655,172 | 32,454,185 | -18.16% | — | — |
| `Gait2DDerivatives.time_jacobian[0]` | 38,745,185 | 33,992,549 | -12.27% | 933,001,221 | 256,245,904,093 |
| `TimeManualIntegrateSymbolicQuadratic.time_quadratic_power_reduction[0]` | 38,465,988 | 31,130,897 | -19.07% | — | — |
| `time_vertex_color_12_vertices_23_edges` | 37,055,503 | 35,594,953 | -3.94% | 567,747,190 | — |
| `time_vertex_color_12_vertices_24_edges` | 35,530,307 | 34,024,098 | -4.24% | 570,115,558 | — |
| `TimeIntegrationRisch03.time_doit[2]` | 30,038,250 | 15,236,378 | -49.28% | 458,620,076 | 6,083,750,974 |
| `TimeIntegrationRisch03.time_doit_risch[2]` | 30,009,252 | 15,281,159 | -49.08% | 453,540,489 | 6,061,774,755 |
| `TimeManualIntegrateNestedRadical.time_nested_sqrt_cubed[0]` | 29,909,503 | 24,987,188 | -16.46% | — | — |
| `TimePow4.time_D[0]` | 22,192,689 | 20,846,586 | -6.07% | 860,299,663 | 15,627,241,192 |
| `TimeManualIntegratePolynomial.time_manualintegrate[2]` | 16,303,055 | 8,506,842 | -47.82% | 221,114,630 | 1,437,916,943 |
| `TimePow16.time_B[0]` | 15,294,857 | 12,368,866 | -19.13% | 269,354,450 | 20,022,838,630 |
| `TimePolyPrintin.time_str[2]` | 11,094,468 | 4,381,622 | -60.51% | 39,930,600 | 392,107,499 |
| `TimePolyPrintin.time_latex[2]` | 10,842,312 | 4,187,360 | -61.38% | 40,761,453 | 571,372,163 |
| `TimeRREF.time_D[0]` | 10,000,862 | 7,784,017 | -22.17% | 221,837,258 | — |
| `TimeGCD_GaussInt.time_op[6]` | 9,659,410 | 7,681,121 | -20.48% | 168,666,517 | 1,324,430,608 |
| `TimeGCD_GaussInt.time_op[8]` | 9,627,634 | 7,651,270 | -20.53% | 239,598,268 | 2,145,407,156 |
| `TimeGCD_GaussInt.time_op[0]` | 9,023,959 | 7,577,513 | -16.03% | 16,333,595 | 94,521,186 |
| `TimeMatrixSolvePyDyFast.time_LUsolve[1]` | 3,667,478 | 2,548,402 | -30.51% | 2,179,363 | 56,627,174 |
