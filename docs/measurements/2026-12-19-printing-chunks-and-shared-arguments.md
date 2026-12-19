# Wide decimal chunks and repeated LaTeX arguments

Verin's release workload harness, one engine thread on macOS/arm64. The
baseline is main `206d2fab`; the candidate is `589a383d`. The measurement
region is the CAS call only: workspace setup, constructing the expression,
and checking the result are outside it. No comparison with another CAS and
no wall-time claims.

A/A on clean main (three alternating process pairs, three fresh-workspace
runs per process) screened 141 workloads. Median absolute log instruction
ratio was 0.002321 (about 0.23%). The largest eligible cases included minimal
polynomial, 500th-power binomial printing, cubic interpolation by `solve`,
and sparse polynomial solving. Matrix computation and LU were not optimization
targets. On main, the nested arctangent rows still checked the retired
`arctan2` spelling; their instruction counts are usable for A/A, but the
result checks failed on both builds. The six repaired fixtures were computed
independently from the approved coordinate notation and pass on both engines
in the final A/B.

Paired A/B (five alternating process pairs, five fresh-workspace runs per
process, `--baselines never`). All 29 result checks pass on both engines.

| Workload | A/A change | Main instructions | Candidate instructions | A/B change |
|---|---:|---:|---:|---:|
| Expanded binomial, degree 500, one-line | 0.00% | 4,382,847 | 4,102,880 | −6.39% |
| Expanded binomial, degree 500, LaTeX | <0.01% | 4,179,085 | 3,903,961 | −6.58% |
| Nested arctangent, depth 2, LaTeX | +0.58% | 8,650 | 6,765 | −21.79% |
| Nested arctangent, depth 5, LaTeX | +0.05% | 47,314 | 12,648 | −73.27% |
| Nested arctangent, depth 10, LaTeX | <0.01% | 1,325,701 | 33,088 | −97.50% |

Wide coefficients now emit two decimal digits at a time from each word-sized
chunk. LaTeX copies the bytes for an identical coordinate rather than walking
that child twice, using the same approach as the existing one-line printer.
The output is unchanged. The first experiment also routed small integers
through the digit-pair writer; it slowed all three matrix LaTeX sizes by
2.1–2.3%, so that change was removed. The final matrix printing rows differ
by at most 0.23%. Smaller binomials, nested logarithms, one-line arctangent,
and the solve/minimal-polynomial controls show no clear differences.

To repeat the paired run:

```sh
CARGO_BUILD_JOBS=2 just bench --compare 206d2fab --only benchmarks.printing: \
  --only TimeSolve01 --only TimeSolveSparsePolySystem \
  --only test_minpoly_issue_23677 --rounds 5 --repeats 5 --threads 1 \
  --baselines never --result target/printing-paired.json
```
