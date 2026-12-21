# Series, limits, solving, and Gröbner workloads

The [named inputs](../../just/mathematica_real_workloads.py) add 39 workloads
from the SymPy tests and this repository's regression tests: 10 series,
8 limits, 10 polynomial solves, and 11 Gröbner bases. These are distinct from
the size-sweep inputs. Two series are also run at a higher truncation order.
The [stored answers](../../benchmarks/mathematica/real-workload-answers.json)
come from Mathematica 15.0.0.

```sh
mkdir -p target/real-workload-screen
just bench-mathematica real-workloads \
  --output target/real-workload-screen/paired.json \
  --references benchmarks/mathematica/real-workload-answers.json
```

Each median uses three paired rounds, five measured calls per engine per
round. Each side warms once before a round. Parsing and the equality checks
are outside the timed call; Mathematica clears its system cache before each
call. The Mathematica result must match the stored `InputForm` answer as well
as agree mathematically with Verin. Series compare the exact terms through
the requested order; Gröbner bases are compared after making each polynomial
monic; solves compare complete finite sets of exact tuples, including empty
sets. Partial solutions are excluded from the timing ranking.

The baseline had no positive checked median loss, but left two solves
incomplete: symmetric quadrics and quadratic fibres over complex roots.
Both are now complete. The solver tries exact algebraic composition when
its cheap zero test is undecided. This resolves zero coefficients,
discriminants and substituted residuals; nonzero denominator guards are
discharged only with a proof. An unsupported or inconclusive composition
still leaves the condition unresolved. These are completeness fixes, not
speedups over the formerly partial answers.

## Ranking by milliseconds lost

Positive values would mean Verin was slower. All 39 answers matched the
stored references. Verin retired fewer instructions and had a lower median
on every row. The observed wall ranges did not overlap on 38 of 39;
these are measurements, not unconditional speed guarantees.

| Workload | Verin (ms) | Mathematica (ms) | ms lost |
| --- | ---: | ---: | ---: |
| `sine-of-sine` | 0.006 | 0.068 | -0.062 |
| `sparse-sine-pole` | 0.014 | 0.089 | -0.075 |
| `laurent-cosecant` | 0.008 | 0.137 | -0.129 |
| `logarithm-of-cosine` | 0.006 | 0.141 | -0.135 |
| `reciprocal-lower-powers` | 0.008 | 0.147 | -0.139 |
| `non-shape-quotient` | 0.060 | 0.201 | -0.141 |
| `rational-nonmonic` | 0.028 | 0.178 | -0.150 |
| `mixed-bivariate` | 0.031 | 0.182 | -0.151 |
| `sparse-monomial-relation` | 0.023 | 0.180 | -0.157 |
| `positive-dimensional-curve` | 0.027 | 0.253 | -0.226 |
| `exponential-of-cosine` | 0.007 | 0.257 | -0.250 |
| `inconsistent-fibre` | 0.020 | 0.338 | -0.318 |
| `nonmonic-quotient` | 0.106 | 0.448 | -0.342 |
| `eighth-root-rational` | 0.023 | 0.451 | -0.428 |
| `circle-and-line` | 0.052 | 0.495 | -0.443 |
| `complex-quadratic-fibres` | 0.159 | 0.857 | -0.698 |
| `eighth-degree-fglm` | 0.074 | 0.948 | -0.874 |
| `minimal-polynomial-lex` | 0.433 | 1.317 | -0.884 |
| `coupled-bilinear` | 0.039 | 1.081 | -1.042 |
| `cyclic-four-lex` | 0.091 | 1.164 | -1.073 |
| `cosine-at-one` | 0.012 | 1.106 | -1.094 |
| `independent-polynomials` | 0.029 | 1.269 | -1.240 |
| `essential-singularity` | 0.022 | 1.295 | -1.273 |
| `minimal-polynomial-fibres` | 0.326 | 1.694 | -1.368 |
| `symmetric-quadrics` | 0.373 | 1.941 | -1.568 |
| `quartic-shape` | 0.256 | 2.176 | -1.920 |
| `quintic-shared-root` | 0.101 | 2.329 | -2.228 |
| `removable-cosine` | 0.010 | 2.741 | -2.731 |
| `eighth-root-rational-160` | 0.975 | 4.296 | -3.321 |
| `degree-six-linear-lift` | 0.792 | 4.380 | -3.588 |
| `logarithm-origin-product` | 0.007 | 3.705 | -3.698 |
| `logarithm-of-cosine-160` | 16.772 | 25.615 | -8.843 |
| `self-power-at-origin` | 0.011 | 10.593 | -10.582 |
| `gruntz-exponential-sine` | 0.070 | 18.319 | -18.249 |
| `gruntz-sine-perturbation` | 0.059 | 18.817 | -18.758 |
| `graph-coloring-lex` | 2.299 | 53.536 | -51.237 |
| `graph-coloring-contradiction` | 2.296 | 59.418 | -57.122 |
| `gruntz-8-4` | 0.364 | 150.232 | -149.868 |
| `gruntz-8-18` | 0.207 | 237.210 | -237.003 |
