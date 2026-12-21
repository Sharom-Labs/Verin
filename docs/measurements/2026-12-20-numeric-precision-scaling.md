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

## Follow-up after queue-b-6

The new baseline is the landed `0514be45`, including the bounded exponential quotients and short-ratio multiplier reuse. Rank the remaining gaps by **excess retired instructions at 10,000 digits**, not by the ratio of noisy subsecond wall times. Complex power still had the largest absolute gap. A cold profile put most of its numerical work in the circular rotation, point angle, exponential and real logarithm. Complex arcsine also spent most of its wide computation in the point-angle pipeline. The changes are below the public operations, not special cases of the benchmark expressions:

- For wide, bounded midpoints with magnitude below four, reduce the exponential and circular arguments by a few exact binary halvings, then round the reduced argument to the working grid. This avoids forming a full-width remainder with cold `log(2)` or π. The exponential reconstructs by squaring (and a bounded reciprocal for negative inputs that need squaring); the circular kernel squares a unit rotation and budgets three guard bits per step. The short-input and general range-reduction paths remain available.
- Align the circular bit-burst widths from the final requested grid, so the last lift doubles the prefix width rather than adding a short final chunk. This also helps sine and cosine evaluations inside wide arctangent refinement.
- Split `atan(p/q)` and `atanh(p/q)` into shrinking-grid blocks from 16,384 working bits rather than 65,536. The full exact split accumulated a denominator much larger than the result. Wide `log(2)` now uses the same block evaluator with `2 atanh(1/3)` and extra guard bits. No change to the smaller seeded range.

The table compares cold releases of `0514be45` and `eb493121` against the same Mathematica 15.0.0 timings. Both releases passed fresh Mathematica containment and requested-width checks at **all 28 pairs** (seven families at 50, 100, 1,000 and 10,000 digits). A separate exact-rational comparison against mpmath at 45 extra digits, or rational elimination for matrices, passed all **84 supported cases per release**. General gamma and Bessel J still declined. Both passes use a 10 s call cap; neither extrapolates beyond 10,000 digits.

| Family | Instructions at 10,000 digits, millions (before → after / Mathematica) | Reduction | Instruction slope (before → after / Mathematica) |
| --- | ---: | ---: | ---: |
| `power_complex` | 1,204.6 → 570.5 / 222.6 | 52.6% | 1.597 → 1.437 / 1.068 |
| `asin_complex` | 561.0 → 480.5 / 199.2 | 14.4% | 1.335 → 1.300 / 0.989 |
| `log_complex` | 390.1 → 230.5 / 130.1 | 40.9% | 1.442 → 1.336 / 1.035 |
| `atan_complex` | 427.7 → 260.1 / 190.5 | 39.2% | 1.417 → 1.309 / 0.981 |
| `exp_algebraic` | 264.3 → 130.5 / 42.5 | 50.6% | 1.472 → 1.316 / 0.844 |
| `sin_algebraic` | 258.2 → 231.3 / 36.1 | 10.4% | 1.434 → 1.415 / 1.020 |
| `log_two` | 146.7 → 85.0 / 16.6 | 42.0% | 1.457 → 1.347 / 0.714 |

The fits use the three checked rungs from 100 to 10,000 digits. At 100 and 1,000 digits, local instruction counts for these rows stayed within 4% of the baseline. The gains are concentrated at 10,000 digits, and the remaining instruction slopes are still steeper than Mathematica's. The largest residual absolute gaps in this follow-up are complex power, complex arcsine and algebraic sine. The 50-digit cold counts were sensitive to startup; none of the seven Mathematica anchors entered the near-second band.

Five more interleaved cold trials per release at 10,000 digits reproduced every instruction reduction and passed all 70 independent enclosure checks. Local median elapsed times fell from 373 → 188 ms for complex power, 143 → 116 ms for complex arcsine, 85 → 40 ms for algebraic exp and 82 → 69 ms for algebraic sine. These medians are a same-machine A/B under shared load, not a new comparison of wall time against Mathematica.

To repeat the pairing, build `sweep` for each revision, use the original baseline store as `--reference-store` for the before pass, then use that pass's store as `--reference-store` for the after pass, with `--only` for each family in the table. The local stores and independent JSONL checks are under `target/precision-followup/`, not committed.

## Residual instruction ratios

The next comparison starts at `25ece896`. Rank families by **Verin / Mathematica retired instructions at their highest checked rung**, rather than by the absolute instruction gap. Both Verin releases were checked independently at all 84 supported points in the 50–10,000-digit sweep (mpmath at 45 additional digits for scalars; exact rational elimination for matrices). The Mathematica 15.0.0 timings are the stored observations of the identical expressions from the original and follow-up passes. The newest stored timing is used when both have one. General gamma and Bessel J still decline, and there is no 10,000-digit Mathematica timing for algebraic arctangent.

| Family | Digits | Before, M instr. | After, M instr. | Mathematica, M instr. | Before ratio | After ratio |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `euler_number` | 10000 | 23.09 | 16.09 | 2.47 | 9.35× | 6.51× |
| `pi` | 10000 | 37.11 | 32.72 | 5.43 | 6.83× | 6.02× |
| `sin_algebraic` | 10000 | 230.17 | 230.81 | 36.14 | 6.37× | 6.39× |
| `log_two` | 10000 | 85.12 | 80.98 | 16.61 | 5.12× | 4.88× |
| `gamma_half` | 10000 | 42.81 | 38.22 | 11.67 | 3.67× | 3.27× |
| `sqrt_complex` | 10000 | 13.00 | 13.04 | 3.89 | 3.34× | 3.35× |
| `exp_algebraic` | 10000 | 130.18 | 127.58 | 42.48 | 3.06× | 3.00× |
| `linear_solve` | 10000 | 6.90 | 6.96 | 2.30 | 3.00× | 3.03× |
| `power_complex` | 10000 | 567.62 | 563.68 | 222.60 | 2.55× | 2.53× |
| `asin_complex` | 10000 | 480.22 | 475.20 | 199.20 | 2.41× | 2.39× |
| `log_complex` | 10000 | 232.06 | 227.57 | 130.11 | 1.78× | 1.75× |
| `cube_root` | 10000 | 11.06 | 10.90 | 7.40 | 1.49× | 1.47× |
| `log_algebraic` | 10000 | 136.79 | 134.92 | 92.05 | 1.49× | 1.47× |
| `atan_complex` | 10000 | 261.43 | 252.74 | 190.50 | 1.37× | 1.33× |
| `atan_algebraic` | 1000 | 5.93 | 6.01 | 4.88 | 1.21× | 1.23× |

The retained changes split the factorial series without multiplying an outgoing numerator of one, bound the omitted Chudnovsky tail using the linear weight only once, and reuse geometric powers across equal-sized subtrees of reciprocal odd series. The fixed-grid quotient estimate uses the exact wide multiplier already shared by the series. These are general kernel changes, not expression-specific dispatch. Five interleaved checked pairs per family at 10,000 digits confirmed instruction reductions of **30.1%** for Euler’s number, **12.4%** for π, **10.8%** for half-integer gamma, and **5.2%** for `log(2)`. Sine and algebraic arctangent were flat in those repeats; do not infer a gain for the other families from single small differences. The remaining gaps are real: arguments using full-width circular reduction, inverse refinement, reciprocal-root variants, and a lower modular-solve crossover were tried, but the tested variants did not give a clear enough improvement to retain.

## Follow-up on the largest residual ratios

Euler’s number, algebraic sine, and π had the highest remaining instruction
ratios at 10,000 digits. Cold profiles showed substantial split and quotient
work for the constants and wide dyadic series evaluation for sine. The
retained changes keep the proof of each enclosure separate from the speedup:

- The factorial series bounds the tail using batches of exact short products,
  packs each leaf to a safe word-pair size, and leaves powers of two out of
  denominator products. Chudnovsky likewise separates powers of two and also
  cancels the common factors of each exact leaf ratio before splitting.
- The fixed-grid quotient discards low bits of each Newton residual before
  multiplying the correction. They affect the new iterate by less than
  3/64 of a grid unit, within the reciprocal’s existing error allowance.
- When a small dyadic circular argument needs at most 16 Taylor terms, its
  sine and cosine correction are evaluated on a guarded grid rather than by
  building a common exact denominator. Term truncation and the alternating
  tails fit within the existing rotation error bound. Larger chunks still
  use binary splitting.

An unconditional switch to the adaptive wide multiplier inside the dyadic
split was not retained: it made algebraic exponential worse without a clear
sine gain.

The table uses the median of five interleaved cold instruction pairs at
10,000 digits. The reference counters are stored Mathematica 15.0.0
observations of the same expressions; Mathematica was not rerun. Both
Verin builds passed every paired check against mpmath at 45 additional
decimal digits, using exact comparisons for interval containment and width.
The four-rung audit also passed all 84 supported points; general gamma
and Bessel J still decline.

| Family | Before, M instr. | After, M instr. | Mathematica, M instr. | Before ratio | After ratio |
| --- | ---: | ---: | ---: | ---: | ---: |
| `euler_number` | 15.97 | 13.13 | 2.47 | 6.46× | 5.32× |
| `sin_algebraic` | 230.20 | 219.58 | 36.14 | 6.37× | 6.08× |
| `pi` | 32.52 | 27.05 | 5.43 | 5.99× | 4.98× |
| `log_two` | 80.29 | 76.54 | 16.61 | 4.83× | 4.61× |
| `exp_algebraic` | 127.04 | 123.97 | 42.48 | 2.99× | 2.92× |
| `power_complex` | 560.13 | 534.17 | 222.60 | 2.52× | 2.40× |
| `erf` | 197.69 | 189.05 | 493.88 | 0.40× | 0.38× |

Euler’s number and π took 17.8% and 16.8% fewer instructions. Algebraic
sine and log(2) took 4.6% and 4.7% fewer, respectively. These remain gaps,
not parity claims; algebraic sine has the largest ratio among the checked
families in this follow-up.
