# Near-one-second high-precision matrix scaling

At a fixed precision, vary the matrix dimension until Mathematica takes 0.75–1.5 seconds. Reuse stored Mathematica observations, interpolate within a bracket when needed, and cap each invocation at 10 seconds and each precision pass at one hour of charged measurement time. Ignore unchecked or censored rows when fitting. Report log–log slopes over the largest three checked dimensions with usable metrics; they are local estimates, not asymptotic bounds.

The inputs are dense symmetric rational matrices with separated positive Gershgorin intervals, and a single rational right-hand side for solves. Mathematica 15.0.0 converts the input to the requested precision and runs numerical `Det`, `LinearSolve`, or `Eigenvalues`. Verin instead uses the exact input, computes determinant or solve exactly, or isolates the real roots of the exact characteristic polynomial, then encloses the answer at the requested precision. Thus these are comparisons of ways to obtain the same high-precision answer from exact data, not benchmarks of interchangeable numeric matrix APIs. Both sides sort the spectrum ascending. No matrix, factorization, or result is cached inside the measured operation.

The measured engine revision is `ef19e218` with the sweep adapter from `7ad0e192`. In the live check, each determinant and every solve entry are compared against independently computed exact Wolfram rationals. Every eigenvalue enclosure is checked against the corresponding refined Wolfram value with 35 extra digits (and at least eight retained guard digits). Comparisons use exact rational endpoints and require both containment and the requested width. Kernel-exchange errors, genuine capped operations, and incomplete audits do not count as successes.

## Reproduce locally

Build `verin-benchmarks`' `sweep` example in release mode, then run the reference pass and pair the stored observations with that executable. Use distinct store paths for each precision and pass; substitute `10000` for the other precision.

```sh
uv run --offline just/mathematica_numeric_matrix_scaling.py --digits 1000 \
  --revision "$revision" --store target/matrix-1000-reference.json
uv run --offline just/mathematica_numeric_matrix_scaling.py --digits 1000 \
  --revision "$revision" --store target/matrix-1000-paired.json \
  --reference-store target/matrix-1000-reference.json \
  --executable target/release/examples/sweep
```

`--script-kernel` runs a fresh kernel per exchange if the interactive kernel is unavailable. The script prelude and kernel startup are outside the operation's instruction and wall counters but inside the charged budget. `--resume --retry-kernel-errors` can retry incomplete kernel exchanges without replacing successful Mathematica timings or discarding a timed abort. The report uses the same selection and fit code as the size-scaling pass.

## Checked points at 1,000 digits

| Operation | Dimension at target | Time (Verin / Mathematica) | Retired instructions, millions (Verin / Mathematica) | Fit dimensions | Instruction slopes (Verin / Mathematica) |
| --- | ---: | ---: | ---: | --- | ---: |
| Determinant | 80 | 0.0193 / 1.382 s | 70.4 / 3516.5 | 36, 54, 80 | 3.033 / 2.752 |
| Solve | 72 | 0.0162 / 0.867 s | 130.6 / 2454.3 | 36, 54, 72 | 3.015 / 2.441 |
| Eigenvalues | 24 | 2.402 / 1.029 s | 7683.4 / 2578.1 | 8, 16, 24 | 2.787 / 2.694 |

All nine selected pairs were checked. The exact determinant and solve pipelines are comfortably ahead on this workload despite the steeper local instruction slopes. The exact eigenvalue pipeline is already about three times as costly in instructions at the target. That result should not be generalized to arbitrary non-symmetric matrices or to a native numerical eigensolver.

## Additional 10,000-digit observations

The first pass had intermittent kernel-exchange failures. Retrying incomplete exchanges with the interactive kernel found the missing determinant and eigenvalue anchors, both of which passed the live Wolfram check. Independently rechecking every retained reference size with exact rational elimination or mpmath's symmetric eigensolver at 45 additional digits gave all 12 checked pairs against the stored Mathematica timings, including the solve anchor. The table uses the independent audit runs for the Verin counters. Retired instructions are the more stable comparison; Verin wall times differed between audit and live pairing.

| Operation | Dimension at target | Time (Verin / Mathematica) | Retired instructions, millions (Verin / Mathematica) | Fit dimensions | Instruction slopes (Verin / Mathematica) |
| --- | ---: | ---: | ---: | --- | ---: |
| Determinant | 21 | 0.00120 / 1.094 s | 2.24 / 2576.8 | 8, 16, 21 | 0.956 / 2.223 |
| Solve | 18 | 0.00334 / 0.933 s | 15.5 / 2177.3 | 8, 16, 18 | 1.120 / 2.143 |
| Eigenvalues | 7 | 3.264 / 1.277 s | 9431.3 / 3074.5 | 6, 7, 8 | 2.382 / 1.833 |

All three anchors are in band. Exact determinant and solve remain ahead in instructions; the eigenvalue pipeline is about 3.1 times as costly. The determinant instruction count at dimension 16 is higher than at 21 on both Verin passes, so its three-point slope should not be extrapolated. Failed exchanges are preserved apart from timed aborts; they are not evidence that the matrix operations took more than ten seconds.

## Follow-up: certified rounded real-root refinement

On the 10,000-digit, dimension-7 case, 594 of 597 samples inside the
measured operation were in real-root refinement. Exact Newton evaluation
made intermediate integers grow with the polynomial degree, and rational
normalization and exact endpoint evaluations added work at that width.

The follow-up keeps the exact characteristic polynomial and its isolating
intervals. It proposes a narrower interval using dyadic Newton steps with
increasing precision and bounded-width Horner evaluations. It only accepts
the proposal if it is inside the old interval and directed Horner evaluations
prove opposite endpoint signs (or exact signs do so if the bounds are
inconclusive). The width comes from the chosen dyadic radius, not from a
Newton convergence estimate. Unsuccessful proposals fall back to the old
exact refinement and bisection.

Paired cold Verin samples against the stored Mathematica 15.0.0 counts:

| Digits | Dimension | Before, M instr. | After, M instr. | Mathematica, M instr. | Before ratio | After ratio |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1000 | 4 | 74.4 | 22.6 | 19.5 | 3.81× | 1.16× |
| 1000 | 8 | 357.2 | 75.4 | 134.4 | 2.66× | 0.56× |
| 1000 | 16 | 2331.3 | 338.8 | 892.8 | 2.61× | 0.38× |
| 1000 | 24 | 7686.5 | 2204.5 | 2578.1 | 2.98× | 0.86× |
| 10000 | 4 | 2820.9 | 698.9 | 625.3 | 4.51× | 1.12× |
| 10000 | 6 | 7141.8 | 1590.6 | 2582.7 | 2.77× | 0.62× |
| 10000 | 7 | 9423.1 | 2065.3 | 3074.5 | 3.06× | 0.67× |
| 10000 | 8 | 14302.8 | 2802.9 | 4399.8 | 3.25× | 0.64× |

All 16 Verin outputs independently enclosed the sorted mpmath symmetric
eigenvalues computed at 45 extra decimal digits and met the requested width.
The paired phase did not invoke Mathematica. The two near-second anchors
used 71% and 78% fewer instructions, respectively. This measures the same
exact-input pipeline, not a replacement numerical eigensolver.

The subsequent wide-series branch reran the same eight pairs after merging
`25b0aacb`. All 16 enclosures checked again. Its ratios at the two anchors
were 0.65× and 0.67×. The table above isolates the earlier refinement
comparison; the later build also includes intervening changes to algebraic
root handling. A separate exact audit cleared the matrix denominators and
formed the characteristic polynomials by the Faddeev–LeVerrier recurrence.
For both refined builds it proved that all 154 reported intervals have
opposite endpoint signs and are disjoint within their spectrum. Since the
number of intervals equals the degree, this certifies each entire spectrum
without relying on the floating-point cross-check.
