# First benchmarks (2026-12-17)

The first `just bench` results: 39 workloads from SymPy's own benchmark suite
(`sympy_benchmarks` at `3a6f8897c083`), translated into Cedar programs and
measured on Cedar `d676d2f` (branch `benchmarks`, main with algebra merged),
release build, macOS on Apple Silicon, disk cache off. Cedar numbers are the
median over 3 processes × 9 runs, each run in a fresh workspace after one
unmeasured warm-up, retired instructions of the measured region only, with the
measurement floor (reading the counters, about 5,740 instructions) subtracted.
The machine was quiet (calibration 1.10x).

The reference numbers are stored, not rerun (`benchmarks/references.json`):

- **SymPy** 1.14.0 on CPython 3.14.3 and **symrs** (abaCAS 0.1.0 wheel, SymPy
  dialect; engine main at `cee6b93cd511`, inferred from the building worktree's
  reflog because the harness did not record it), both from symrs's
  `slow_review` bench phase of 2026-12-13: one call of the benchmark method
  after its setup, instructions read around the call. That machine was shared
  with other work, so their seconds are screening numbers and are not compared.
- Their harness floor (the no-op benchmark item: 25,425 instructions for SymPy,
  31,302 for symrs) is subtracted before comparing. Both references include the
  Python call into the engine; Cedar's numbers are the Rust API with no binding.
  For the smallest items (a few thousand instructions) that difference is most
  of the ratio, so read them as "Rust API against a Python call", not as kernel
  speed.

Ratios are Cedar over the reference: below 1, Cedar did less work.

| Workload | Cedar | symrs | Cedar / symrs | SymPy | Cedar / SymPy |
|---|---:|---:|---:|---:|---:|
| `TimeExpand.time_expand_nothing_todo[0]` | 172,381 | 315,470 | 0.546 | 4,231,927 | 0.041 |
| `TimeExpand.time_expand_arit[0]` | 192,614 | 1,054,158 | 0.183 | 10,299,910 | 0.019 |
| `TimeGCD_LinearDenseQuadraticGCD.time_op[0]` | 1,264,322 | 2,213,731 | 0.571 | 11,099,663 | 0.114 |
| `TimeGCD_LinearDenseQuadraticGCD.time_op[3]` | 3,551,888 | 6,098,555 | 0.582 | 25,391,955 | 0.140 |
| `TimeGCD_LinearDenseQuadraticGCD.time_op[6]` | 7,293,572 | 12,770,838 | 0.571 | 58,470,223 | 0.125 |
| `TimeGCD_SparseGCDHighDegree.time_op[0]` | 379,699 | 807,915 | 0.470 | 4,909,536 | 0.077 |
| `TimeGCD_SparseGCDHighDegree.time_op[3]` | 876,281 | 1,446,687 | 0.606 | 9,286,421 | 0.094 |
| `TimeGCD_SparseGCDHighDegree.time_op[6]` | 2,049,655 | 2,484,903 | 0.825 | 16,132,724 | 0.127 |
| `TimeGCD_QuadraticNonMonicGCD.time_op[0]` | 969,922 | 1,372,497 | 0.707 | 6,959,352 | 0.139 |
| `TimeGCD_QuadraticNonMonicGCD.time_op[3]` | 2,705,038 | 5,569,198 | 0.486 | 19,941,224 | 0.136 |
| `TimeGCD_QuadraticNonMonicGCD.time_op[6]` | 8,536,789 | 33,390,010 | 0.256 | 96,173,069 | 0.089 |
| `TimeGCD_SparseNonMonicQuadratic.time_op[0]` | 394,776 | 652,936 | 0.605 | 3,642,337 | 0.108 |
| `TimeGCD_SparseNonMonicQuadratic.time_op[3]` | 711,765 | 695,738 | 1.023 | 4,229,555 | 0.168 |
| `TimeGCD_SparseNonMonicQuadratic.time_op[6]` | 1,090,492 | 734,676 | 1.484 | 4,811,345 | 0.227 |
| `Time_Arit.time_neg[0]` | 4,197 | 5,018 | 0.836 | 8,800 | 0.477 |
| `Time_Arit.time_Add_x1[0]` | 4,458 | 16,724 | 0.267 | 85,086 | 0.052 |
| `Time_Arit.time_Add_1x[0]` | 4,244 | 9,764 | 0.435 | 95,527 | 0.044 |
| `Time_Arit.time_Add_xy[0]` | 3,183 | 4,333 | 0.735 | 7,228 | 0.440 |
| `Time_Arit.time_Add_xyz[0]` | 3,756 | 13,795 | 0.272 | 140,919 | 0.027 |
| `Time_Arit.time_Add_thousands[0]` | 10,311,098 | 6,048,557 | 1.705 | 101,691,982 | 0.101 |
| `Time_Arit.time_Mul_xy[0]` | 3,109 | 6,559 | 0.474 | 160,857 | 0.019 |
| `Time_Arit.time_Mul_xyz[0]` | 3,777 | 17,869 | 0.211 | 200,278 | 0.019 |
| `Time_Arit.time_Div_xy[0]` | 7,078 | 13,287 | 0.533 | 594,203 | 0.012 |
| `Time_Arit.time_Div_2y[0]` | 8,077 | 20,343 | 0.397 | 561,462 | 0.014 |
| `Time_Arit.time_pow2[0]` | 4,257 | 11,197 | 0.380 | 84,816 | 0.050 |
| `Time_Arit.time_pow100[0]` | 4,257 | 54,139 | 0.079 | 50,538 | 0.084 |
| `Time_assumption.time_ncpow[0]` | 39,053 | 137,774 | 0.283 | 1,932,671 | 0.020 |
| `TimeNestedLogPrinting.time_str[0]` | 13,865 | 149,719 | 0.093 | 405,187 | 0.034 |
| `TimeNestedLogPrinting.time_str[1]` | 58,526 | 388,105 | 0.151 | 1,860,720 | 0.031 |
| `TimeNestedLogPrinting.time_str[2]` | 113,127 | 683,749 | 0.165 | 3,743,746 | 0.030 |
| `TimePolyPrintin.time_str[0]` | 46,849 | 647,377 | 0.072 | 7,604,862 | 0.006 |
| `TimePolyPrintin.time_str[1]` | 237,962 | 3,138,713 | 0.076 | 38,854,509 | 0.006 |
| `TimePolyPrintin.time_str[2]` | 10,848,784 | 39,930,600 | 0.272 | 392,107,499 | 0.028 |
| `TimeNestedLogPrinting.time_latex[0]` | 16,611 | 195,864 | 0.085 | 300,504 | 0.055 |
| `TimeNestedLogPrinting.time_latex[1]` | 64,174 | 525,836 | 0.122 | 1,211,756 | 0.053 |
| `TimeNestedLogPrinting.time_latex[2]` | 122,318 | 704,608 | 0.174 | 2,394,001 | 0.051 |
| `TimePolyPrintin.time_latex[0]` | 52,468 | 1,043,677 | 0.050 | 10,465,774 | 0.005 |
| `TimePolyPrintin.time_latex[1]` | 266,658 | 3,534,270 | 0.075 | 53,156,005 | 0.005 |
| `TimePolyPrintin.time_latex[2]` | 10,887,853 | 40,761,453 | 0.267 | 571,372,163 | 0.019 |

Geometric mean of Cedar / symrs: 0.31 over the 39 workloads; Cedar uses more
instructions than symrs on 3. Cedar / SymPy: 0.047; Cedar is ahead on all 39.

Findings:

- **Adding one term to a 5,000-term sum** (`time_Add_thousands`) costs Cedar
  10.3 million instructions, 1.7x symrs: construction re-canonicalizes all
  5,000 terms. This is the kernel's construction path (the first performance
  target in `2026-12-17-call-paths.md`).
- **Expression gcd of sparse non-monic quadratics** grows faster than symrs
  with the number of variables: 0.61x at 2 variables, 1.02x at 4, 1.48x at 6
  (`TimeGCD_SparseNonMonicQuadratic`). The algebra lane noted multivariate gcd
  as correct but slow.
- Printing is 4 to 20 times cheaper than symrs and 20 to 200 times cheaper than
  SymPy (nested logarithms, the expanded binomial up to degree 500 with its
  150-digit coefficients).

## Expected results

Every run checks each result (exact text, or length and FNV-1a hash for long
results). The stored results were verified independently before storing: the
expanded binomials against `math.comb` for every coefficient and exponent pair,
the nested logarithms and the 5,000-term sum by construction of the expected
string, and the small results by hand (`x/y`, the gcds equal `d` of each
example, expanded). Result text is Cedar's one-line form or LaTeX, so it differs
from SymPy's spelling (`x·y`, `x²`, term order) while being the same value.

## Noise floor (A/A)

`just bench --compare HEAD` on a clean tree builds the same commit a second time
(exported, in its own target directory) and alternates processes of the two
builds, 5 processes each × 9 runs. Two A/A runs on the 25 workloads then present:

| | A/A 1 (`121cfce`) | A/A 2 (`7a43446`) |
|---|---:|---:|
| median abs(ln(B/A)) | 0.0013 | 0.0004 |
| geometric mean B/A | 1.0031 | 1.0044 |
| largest change, workloads under 10,000 instructions | +3.8% (171 instructions) | +3.9% (123) |
| largest change, larger workloads | −2.1% | −1.4% |

The small workloads move by up to about 200 instructions between two builds of
identical code (code layout); the largest, allocation-heavy workloads (degree
500 printing, 11 million instructions) drift by up to about 2% between
processes. So:

- a comparison calls a change only beyond the larger of the run's own process
  spread, 2%, and 300 instructions;
- a regression against this machine's baselines is an instruction increase of
  more than 5% plus 300 instructions over the rolling median (the test runner's
  rule, with the tolerance sized to this noise rather than its 10% plus 50,000).

Within one build and process the counts are steadier: most workloads repeat to
the instruction across processes (spread 0.0% in the table run).

## A real A/B

`just bench --compare 66b8cd3` (main before speed round 2) against this branch
found the speed round's construction work: `time_Add_thousands` 11,469,012 →
10,319,941 (0.900, called faster), the printing workloads 0.8–1.0% cheaper
(below the 2% threshold now), everything else the same.
