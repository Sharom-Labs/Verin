# Wide-precision inverse elementary functions

The follow-up screen on `55b6cbb5` ranked the existing numerical workloads
alongside the printing, sparse solve, limit, and ring-series controls. Complex
arcsine, power, arctangent, and logarithm were the largest measured costs.
The A/A comparison checked all 72 outputs and had a median absolute log
instruction ratio of 0.001955 (about 0.20%). The expanded screen adds real
arctangent and logarithm of algebraic arguments at 5,000 and 30,000 digits.

The evaluator now refines wide arctangents and positive logarithms from
lower-precision values. For arctangent, sine and cosine of the current
angle recover the tangent of the error; the omitted cubic term is bounded
on the next grid. For logarithm, an exponential of the negated estimate
reduces the correction to `log(1+u)` with small `u`; two terms suffice on
each next grid. Both retain their previous argument reductions and input
radius handling. For sufficiently short exact nonreal arctangent and
hyperbolic arctangent inputs, the two angles combine into one without
crossing the principal cut, and the real logarithm keeps its exact ratio.
Sine and cosine share one exact split tree, including when used by complex
powers. Long fixed-point quotients use a Newton reciprocal estimate, then
verify and if necessary correct its exact remainder.

All 76 output checks passed on both builds, first against `55b6cbb5` and
again after merging `ab660ff8`. Among the original cases, complex arcsine
and complex arctangent saved the most instructions. The table compares
`315e9bad` with `ab660ff8`.

An earlier candidate slowed real exp at 1,000 digits. The final split
reuses the unit-weight leaf instead of rebuilding it. In a seven-pair,
ten-repeat retest, real exp was within the measured noise, as were the
other small differences except complex exp at 1,000 digits (3.9% fewer
instructions).

| Workload | Digits | Main instructions | Candidate instructions | Reduction |
|---|---:|---:|---:|---:|
| `arcsin(3/8 + 5I/8)` | 30,000 | 6,133,411,374 | 3,424,149,326 | 44.2% |
| `arctan(5/4 + 3I/8)` | 30,000 | 3,054,915,424 | 1,729,233,663 | 43.4% |
| `(5/4 + 3I/8)^(3/8 + 5I/8)` | 30,000 | 4,852,384,930 | 4,379,172,689 | 9.8% |
| `log(5/4 + 3I/8)` | 30,000 | 2,103,197,237 | 1,778,034,214 | 15.5% |
| `arctan(x=-5/4, y=3/8)` | 30,000 | 1,433,829,418 | 1,220,858,321 | 14.9% |
| `arctan(sqrt(2)/4)` | 30,000 | 4,370,764,331 | 2,101,219,172 | 51.9% |
| `arctan(sqrt(2)/4)` | 5,000 | 128,649,903 | 100,597,885 | 21.8% |
| `log((sqrt(2)+1)/3)` | 30,000 | 1,487,074,372 | 1,040,500,248 | 30.0% |
| `log((sqrt(2)+1)/3)` | 5,000 | 66,600,885 | 54,272,623 | 18.5% |

Only the call to `numeric` is measured on the native cases. Three
alternating process pairs each made one measured run per workload after
a warm-up. Each run used a fresh workspace and one engine thread, with
rolling baselines disabled. Workload output checks compare decimal
previews; independent enclosure checks test containment and width.
Wall-time comparisons are not claimed. For nine 30,000-digit evaluations,
an independent high-precision reference lay inside the public enclosure and
both endpoints agreed with its rounding to 30,000 digits.

An exact rational chunk decomposition for arctangent, broader Newton
division inside square root and exp, and bypassing the existing short
logarithm series were tried and not retained: they slowed some of the
measured workloads.

To repeat the paired measurement from the candidate:

```sh
CARGO_BUILD_JOBS=2 just bench --compare ab660ff8 --only verin:numeric: \
  --only TimePolyPrintin --only TimeSolveSparsePolySystem \
  --only test_gruntz_evaluation --only test_rs_series \
  --rounds 3 --repeats 1 --threads 1 --baselines never \
  --result target/numeric-paired.json
```
