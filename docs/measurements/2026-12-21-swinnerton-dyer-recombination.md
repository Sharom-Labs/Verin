# Exact trace recombination on crowded modular images

Swinnerton–Dyer polynomials have degree `2^n` and are irreducible over the rationals. At every good prime the modular factors have degree at most two, so the number of subsets can be huge even when there is no rational factor. The existing modular degree screens and quadratic-composition proof are still tried first. The new bounded trace knapsack handles crowded monic inputs using a reduction heuristic with [exact exclusion and division checks](../design/polynomial-factoring.md#univariate-factorization-and-its-evidence). It adds no dependency or public option.

## Paired measurements

Release control `74204acb`, candidate `88352393`. Three alternating process pairs, each with one warm-up and three timed calls, with the disk cache off. Times below are medians, excluding parsing and printing. The cap for the two uncompleted control rows was five seconds from process launch. An independent integer polynomial multiplication check recovered the exact input from every completed result; for the Swinnerton–Dyer rows the result was exactly the known irreducible polynomial. For the translated product it also recovered each known factor separately.

| Input | Control ms | Candidate ms | Candidate retired instructions | Mathematica 15 ms |
|---|---:|---:|---:|---:|
| `S_2` | 0.0097 | 0.0103 | 0.088 M | 0.0475 |
| `S_3` | 0.0548 | 0.0526 | 0.620 M | 0.1225 |
| `S_4` | 0.238 | 0.236 | 3.40 M | 0.522 |
| `S_5` | 0.947 | 0.940 | 13.8 M | 2.46 |
| `S_6` | 8.21 | 8.49 | 86.8 M | 9.16 |
| `S_7` | 13.52 | 13.34 | 148.7 M | 154.71 (separate earlier check) |
| `S_8` | >5,000 (timeout) | 604 | 8,467 M | — |
| `S_6(x) S_6(x+1)` | >5,000 (timeout) | 327 | 4,294 M | — |

The reported five-second timeout at `S_7` did not reproduce on this control; the existing quadratic-composition proof already handles it. This change chiefly helps `S_8` and the translated product. Mathematica medians are from the [stored sweep](../../benchmarks/mathematica/sweeps.json) except `S_7`, which uses the [separately measured result](2026-12-20-polynomial-factoring.md#swinnertondyer). There is no reference measurement here for `S_8`.

## Dense univariate factoring controls

The same paired procedure used every size from the stored `factor_univariate` sweep. Printed factors agreed exactly between revisions. All control instruction ratios (including `S_2` through `S_7`) were within 1.5% of baseline; the largest increase on the dense ladder was 0.8%. Sub-millisecond wall differences are not meaningful at this scale.

| Ladder size | Control ms | Candidate ms | Mathematica 15 ms | Candidate / control instructions |
|---:|---:|---:|---:|---:|
| 10 | 0.238 | 0.235 | 0.392 | 1.002× |
| 20 | 0.452 | 0.465 | 1.57 | 1.008× |
| 40 | 0.851 | 0.852 | 3.31 | 0.999× |
| 80 | 4.10 | 4.20 | 15.59 | 1.004× |
| 120 | 5.70 | 5.68 | 25.66 | 1.001× |
| 160 | 10.72 | 10.78 | 40.04 | 1.001× |
| 240 | 13.55 | 13.32 | 84.03 | 1.000× |
| 320 | 24.53 | 24.78 | 177.16 | 1.001× |
