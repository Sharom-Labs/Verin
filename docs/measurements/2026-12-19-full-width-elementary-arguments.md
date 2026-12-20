# Full-width elementary arguments and moderate-precision powers

The native CAS-only screen added 50-, 250-, 1,000-, and 30,000-digit
workloads for exp, circular functions, real and complex square roots, a
cube root, and half-integer gamma. It also added moderate-precision rows
for a positive real binary fractional power. The simple inputs come from
the Numbers measurements; `exp(sqrt(2))` and `sin(sqrt(2))` exercise
composed expressions with full-width arguments. General gamma could not
be benchmarked: for `gamma(5/4)` guaranteed numerical evaluation is not
available. `zeta` is not a registered function. These availability gaps
were checked at 50, 1,000 and 30,000 digits, not treated as timings.

Release runs measured only `numeric`, excluding parsing, workspace setup
and output checking. A/A compared main `935fc5cf` against `ac4c4c16`,
which adds the benchmarks without changing the engine. A/A and A/B used
three alternating process pairs, one fresh-workspace run per process, one
engine thread, and no rolling baseline updates. A/A passed all 52 output
checks and had a median absolute log instruction ratio of 0.002161 (about
0.22%). The four heaviest rows on main were complex power, complex
arcsine, cube root, and exp of an algebraic argument. At moderate
precision the 1,000-digit positive binary fractional power was heaviest.

A/B compared `935fc5cf` with `5381aa9e`. All 52 output checks passed on
both builds. The fixtures check decimal previews; the enclosure tests
check containment and width independently.

| Workload | Digits | Main instructions | Candidate instructions | Reduction |
|---|---:|---:|---:|---:|
| `(5/4 + 3I/8)^(3/8 + 5I/8)` | 30,000 | 19,653,216,140 | 4,842,690,337 | 75.4% |
| `arcsin(3/8 + 5I/8)` | 30,000 | 15,137,303,887 | 6,141,549,341 | 59.4% |
| `(5/4)^(1/3)` | 30,000 | 8,113,233,719 | 1,327,898,334 | 83.6% |
| `exp(sqrt(2))` | 30,000 | 7,579,506,868 | 837,869,688 | 88.9% |
| `(5/4)^(3/8)` | 250 | 1,001,663 | 605,460 | 39.6% |
| `(5/4)^(3/8)` | 1,000 | 14,851,241 | 949,595 | 93.6% |

For full-width reduced exp and circular arguments, the evaluator now
splits the argument into exact dyadic chunks of geometrically increasing
width. The later chunks are small enough to need very few Taylor terms.
The products of chunk exponentials or rotations reconstruct the result
with explicit bounds for tails, truncation and input enclosure error.
This helps exp of an irrational argument and the exp used by general
powers; it does not replace the existing short-argument path. Complex
arcsine benefits from further half-angle reduction for wide arctangent
arguments. At moderate precision, eligible positive real powers can use
the existing successive-root algorithm before the general log/exp path.
The 50-digit power was slower when the shortcut was enabled there; the
retained cutoff leaves that tier alone. A separate trial of broad early
exp dispatch was also discarded after it slowed moderate inputs.

Standalone circular functions, square roots, and half-integer gamma did
not show a clear change. The initial pass also flagged two small wins on
paths not expected to change; a retest of the 1,000-digit real exp and
50-digit cube root with seven pairs and ten repeats found no clear change. Half-integer gamma follows its exact rewrite to
a rational multiple of `sqrt(pi)`, not a general gamma approximation.
The two largest remaining costs in this corpus are complex arcsine and
complex power. No wall-time comparison is claimed.

To repeat A/A, run this from `ac4c4c16`; for A/B, use the candidate:

```sh
CARGO_BUILD_JOBS=2 just bench --compare 935fc5cf --only verin:numeric: \
  --rounds 3 --repeats 1 --threads 1 --baselines never \
  --result target/numeric-neighbors-paired.json
```
