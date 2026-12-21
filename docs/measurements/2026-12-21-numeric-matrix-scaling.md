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
