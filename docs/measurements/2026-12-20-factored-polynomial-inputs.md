# Keep factored polynomial inputs factored

For a visible common multiplier `P`, use `gcd(P A, P B) = P gcd(A, B)`
up to the canonical sign. Read `P`, `A` and `B` in the original generator
layout, take the exact GCD of the reduced inputs, and restore the rational
content and positive leading coefficient. Recording still uses the full
cofactor path. For `factor`, a product of flat integer polynomial sums
can be factored a piece at a time: irreducible factors and multiplicities
combine without expanding the product. Rational functions and bounded
factorization keep their existing domain and checkpoint paths.

## Paired measurements

Release baseline `9ea07407`, candidate `159c615e`. The same workloads ran
in seven alternating process pairs of eleven samples per side with caches
off, normal priority and no gate or Rust build in progress. The one-minute
load average was 5.1–5.3 in the A/B run. Instructions exclude the harness
floor. The A/A column gives the absolute difference between same-binary
instruction medians. Checking per-call instructions per cycle against the
A/A run and filtering low-IPC samples did not explain either speedup. In
a targeted rerun, five complete pairs with 27 samples per side confirmed
all four rows before a concurrent build interrupted the remaining pairs.
The Mathematica 15 counts are the stored, independently checked medians.

| Workload | Before instructions | After instructions | Mathematica instructions | A/A difference | Before → after wall |
|---|---:|---:|---:|---:|---:|
| Dense quadratic GCD, size `[0]` | 279,036 | 160,972 | — | 0.02% | 17.8 → 10.5 µs |
| Dense quadratic GCD, size `[3]` | 686,371 | 247,680 | 599,925 | 0.16% | 44.2 → 16.0 µs |
| Dense quadratic GCD, size `[6]` | 1,525,755 | 373,748 | 796,822 | 0.07% | 101.2 → 24.1 µs |
| Multivariate factor lifting workload | 1,672,938 | 399,896 | 534,592 | 0.15% | 112.8 → 25.7 µs |

The dense quadratic rows are `TimeGCD_LinearDenseQuadraticGCD.time_op`;
the aliases showed the same improvements. All 109 A/B workload answers
matched the stored checks: 37 were faster by instructions and none were
flagged slower.

## Ranked-gap controls

These ratios are candidate retired instructions divided by the checked
Mathematica medians. The selected sweeps agreed with the baseline on the
full answer or an exact specialization of a large answer.

| Previously ranked gap | Rechecked size | Instruction ratio |
|---|---:|---:|
| No-op expansion | — | 0.348× |
| Czichowski, lexicographic / graded lexicographic | — | 0.534× / 0.272× |
| Dense / Fateman / sparse expansion | 100 / 25 / 12 | 0.445× / 0.144× / 0.580× |
| Univariate / multivariate factoring | 320 / 14 | 0.758× / 0.121× |
| Swinnerton–Dyer | 7 (degree 128) | 0.093× |
| Univariate / multivariate GCD | 3200 / 25 | 0.650× / 0.206× |
| Partial-fraction / Hermite integration | 32 / 32 | 0.00134× / 0.00683× |

Degree 128 took 17.5 ms here against the stored 154.7 ms, with the same
exact irreducible result. The expanded multivariate GCD at size 2 is a
small cold-process regression: 1.144M to 1.227M instructions in a separate
17-pair recheck (A/A: 1.145M to 1.145M). It remains at 0.248× Mathematica
instructions. The Gaussian GCD control is unchanged by these commits;
the separately measured Gaussian specialization reaches 0.172–0.178× Mathematica instructions.
