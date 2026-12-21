# Scaling with requested decimal precision

This is the fixed-precision version of the [near-second comparison](2026-12-20-near-second-scaling.md). The only rungs are **50, 100, 1,000 and 10,000 decimal digits**. Use the nearest completed Mathematica timing as an anchor; a family that never reaches the 0.75–1.5 s band remains off target. Fit the largest three independently checked pairs where available, separately for wall time and retired instructions. Do not extrapolate to 30,000 digits.

The 23 families include real, algebraic and complex elementary functions; constants, gamma, error functions and Bessel J; and a determinant and linear solve. The 24×24 and 8×8 matrix inputs are exact rational and diagonally dominant. These measure computing a numeric answer from exact input, not factoring matrices of rounded floating-point entries. No machine floats enter either workload generator.

Both sides run cold with a 10 s cap per invocation. The total charged budget is 3,600 s; it includes calls, startup and external checks, not build time or waiting for the measurement lock. Reused timings retain their original charge. Record a cutoff or unsupported operation as such, never as a completed timing or as a slope sample. Under load, use instructions to distinguish growth from wall-time scheduling noise.

A pair counts only if the returned intervals are narrow enough and enclose the independently evaluated reference. Scalar transcendental references use 35 extra digits; exact matrix results are checked against an exact rational answer, which also works for a singleton interval. Reference points and enclosure endpoints are compared as rational numbers outside the measured operation. This checks the numerical output against an independent implementation; it is not a proof of the reference's transcendental rounding.

```sh
cargo build --locked --release -p verin-benchmarks --example sweep
mkdir -p target/numeric-precision
python3 just/mathematica_numeric_scaling.py \
  --executable target/release/examples/sweep --revision "$(git rev-parse HEAD)" \
  --store target/numeric-precision/baseline.json
```

Use `--resume --retry-inconclusive` with the same executable to retry missing or inconclusive rows without replacing checked pairs. Use `--reference-store` and a new store to remeasure a different build against the saved Mathematica timings, including fresh witness checks. The store retains every requested rung and generates a Markdown ranking with both fits.

## Baseline results

The baseline release executable (`f94e8cd8`, before either numeric change) visited all 92 cases against Mathematica 15.0.0. The checkpointed pass charged 419 of 3,600 seconds, including its verification retries. Mathematica returned 89 timings; 75 rows passed the Mathematica containment check. None of the completed timings reached the near-second band (the largest was 0.214 s). The 10-second deadlines on missing timings or checks are censored observations, not measured arithmetic costs.

A separate capped run checked all 84 supported baseline results against mpmath at 45 extra digits or against exact rational elimination for matrices. General gamma at `7/6` and Bessel J at `(1, 5/4)` declined at all four precisions with `PrecisionNotReached`; neither gets a speed verdict. The independent run distinguishes a missed Wolfram check from a wrong or wide Verin enclosure.

Selected baseline results, ranked here by work worth investigating rather than by a noisy subsecond wall-time ratio:

| Family | Checked fit digits | Instruction slopes (Verin / Mathematica) | 10,000-digit instructions (Verin / Mathematica) |
| --- | --- | ---: | ---: |
| `erf` | 100, 1,000, 10,000 | 1.75 / 1.08 | 10,501 M / 494 M |
| `pi` | 100, 1,000, 10,000 | 1.47 / 0.91 | 122.9 M / 5.4 M |
| `exp_algebraic` | 100, 1,000, 10,000 | 1.46 / 0.84 | 263 M / 42 M |
| `sin_algebraic` | 100, 1,000, 10,000 | 1.50 / 1.02 | 345 M / 36 M |
| `log_complex` | 100, 1,000, 10,000 | 1.44 / 1.04 | 388 M / 130 M |
| `log_two` | 100, 1,000, 10,000 | 1.45 / 0.71 | 144 M / 17 M |
| `linear_solve` | 100, 1,000, 10,000 | 0.31 / 0.06 | 7.2 M / 2.3 M |
| `determinant` | 100, 1,000, 10,000 | 0.04 / 0.02 | 13.6 M / 48.9 M |

`erfc` shared `erf`'s large absolute gap, but its largest-rung Mathematica check timed out. Its 10,000-digit Verin measurement (10.48 billion instructions) passed the separate mpmath check. Complex power also deserves profiling: its baseline 10,000-digit Verin measurement retired 1.29 billion instructions to Mathematica's 223 million, with independent mpmath containment but without a completed Mathematica reference check at that rung. The checked determinant work is nearly flat in precision; a noisy wall-time comparison would incorrectly prioritize it over operations with much larger instruction growth.

## Error functions

The original axis evaluation performed rounded ball products and a division for every term. The replacement binary-splits exact term ratios for small dyadic arguments on either axis. It uses a factorial lower bound to bound the geometric tail, rounds only at the end, and retains the interval recurrence and real-tail path outside its eligibility bounds. It applies to `erf`, `erfc`, and `erfi`, including pure imaginary arguments; it is not specific to the measured input.

The paired local release builds at the same input `5/4` were independently checked against mpmath 1.3 at 45 extra digits. Both builds passed containment and width at all four rungs. These instruction counts isolate the axis algorithm before changing π:

| Workload | Digits | Before | After | Reduction |
| --- | ---: | ---: | ---: | ---: |
| `erf` | 100 | 3.411 M | 0.838 M | 4.1× |
| `erf` | 1,000 | 49.109 M | 4.031 M | 12.2× |
| `erf` | 10,000 | 10,477.173 M | 291.795 M | 35.9× |
| `erfc` | 100 | 3.358 M | 0.600 M | 5.6× |
| `erfc` | 1,000 | 49.044 M | 3.964 M | 12.4× |
| `erfc` | 10,000 | 10,476.441 M | 292.307 M | 35.8× |

At 50 digits the new path is not selected. At 10,000 digits, elapsed time in that local A/B fell from 2.13 s to 0.048 s for `erf` and from 1.86 s to 0.053 s for `erfc`. These are local A/B timings, separate from the Mathematica fits.

## π

Beyond the constant seed, the binary-split Chudnovsky sum replaces the two slower Machin arctangents. The exact split has a geometric bound on the alternating remainder. The square-root floor, quotient estimate and final truncation keep the computed midpoint within two units, leaving one unit for the cache's truncation. The seeded values and extracted Machin reference are unchanged.

The combined release build (`546567ce`) passed the same independent check on all 84 supported cases, including the eight matrix cases. At 10,000 digits, π retired **123.2 M → 37.5 M** instructions (3.3× fewer), with local wall times of 29.5 → 8.2 ms. Mathematica still retired fewer instructions for π (5.4 M). The cheaper π also reduced half-integer gamma from **128.9 M → 42.9 M** instructions and algebraic sine from **342.3 M → 257.5 M**. With both changes, `erf` and `erfc` each went from about **10.49 B → 206 M** instructions (51× fewer), below Mathematica's 494 M and 492 M respectively. The seed covers the three smaller π rungs, so the new constant evaluator does not run there.

A focused Mathematica rerun also checked all 24 rows for π, half-integer gamma, `erf`, `erfc`, determinant, and linear solve. At 10,000 digits it timed `erf` at 52 ms versus 142 ms and `erfc` at 43 ms versus 214 ms. The rerun charged 23 additional seconds, excluding the carried-forward reference budget. The matrix rerun is coverage, not an isolated linear-algebra A/B: `main` advanced between the two builds.

Over 100, 1,000, and 10,000 digits, the independently checked local instruction slope fell from 1.75 to 1.27 for `erf` and from 1.75 to 1.26 for `erfc`; Mathematica's corresponding slopes were 1.08 and 1.07. These are reductions in both absolute work and growth over the sampled range, not a claim that Verin's curve is now flatter than Mathematica's. For π, the fit straddles the seed boundary: 1.49 before, 1.23 after, and 0.91 for Mathematica.
