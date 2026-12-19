# High-precision evaluation of short arguments

The native benchmark harness now includes the high-precision inputs from the
Numbers measurements. Parsing the input, setting up the workspace and
checking the result are outside the measured CAS call (`numeric`). The
release runs used one engine thread on macOS/arm64, with no rolling baseline
updates or timing comparisons against another CAS.

A/A compared main `48af99c2` with `47807697`, which adds the workload fixtures
and runner but does not change the engine. A/A and A/B each used three
alternating process pairs and one fresh-workspace run per process. The A/A
median absolute log instruction ratio was 0.0007 (about 0.07%); the individual
30,000-digit rows' noise estimates were 0.09–0.33%. These rows dominated the
screen: they each cost billions of instructions, versus 41 million for the
Gruntz limit suite, 8.6 million for the ring-series suite, and roughly 4
million each for the largest binomial printers and nonlinear solve controls.
The separate structural assumptions workload was about 39,000 instructions;
standalone parsing was not ranked by this screen.

A/B compared `48af99c2` with `4ce76467`. All 31 result checks passed on both
builds. The numeric fixtures check the displayed prefix; independent
high-precision enclosure tests check containment and width.

| 30,000-digit workload | Main instructions | Candidate instructions | Reduction |
|---|---:|---:|---:|
| Real arctangent | 6,365,419,959 | 489,981,715 | 92.3% |
| Coordinate arctangent | 13,254,518,782 | 1,428,412,092 | 89.2% |
| Complex arctangent | 20,026,272,412 | 3,050,079,258 | 84.8% |
| Complex arcsine | 15,093,285,997 | 15,061,679,234 | No clear change |
| Complex logarithm | 14,652,238,838 | 2,090,011,052 | 85.7% |
| Positive real fractional power | 16,656,309,262 | 184,366,735 | 98.9% |
| Complex power | 32,163,900,305 | 19,579,708,979 | 39.1% |

Short exact slopes stay rational through arctangent reduction. Binary
splitting sums the reduced series with small exact term ratios instead of
full working-width coefficients. A normalized short dyadic logarithm uses
its exact atanh ratio in the same splitter. A positive real base with a small
binary fractional exponent uses successive square-root enclosures and an
integer power; other bases and exponents retain the general path.

The largest remaining cost is complex power (19.6 billion instructions).
The 1,000-digit, printing, solving, minimal-polynomial and limit controls
showed no clear change. One small series row initially read +4.95% against
4.56% noise; a dedicated run with seven pairs and ten repeats found +0.68%
against 4.22% noise, so the initial result did not reproduce.

To repeat A/A, run this from the benchmark-only commit `47807697`. For A/B,
run it from the candidate:

```sh
CARGO_BUILD_JOBS=2 just bench --compare 48af99c2 --only verin:numeric: \
  --only TimePolyPrintin --only TimeSolveSparsePolySystem --only TimeSolve01 \
  --only test_minpoly_issue_23677 --only test_rs_series \
  --only test_gruntz_evaluation --rounds 3 --repeats 1 --threads 1 \
  --baselines never --result target/numeric-paired.json
```
