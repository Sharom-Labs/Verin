# Scaling polynomial GCD with exact cofactors

The wide dense integer path uses a degree-preserving modular image over
65537. Products in that field can use a single transform, without
lifting and reconstructing integer convolution coefficients. A final
half-GCD row can supply both cofactors; their products with the candidate
are checked exactly by evaluating at a base larger than every coefficient
of the product residual. The modular degree bounds the true GCD degree.
If the cofactors cannot be recovered or the products do not agree, the
implementation uses checked packed division and the previous fallbacks.

The multivariate path proves that both inputs depend on the same integral
linear form `x0 + sum(wi*xi)`, by comparing partial-derivative streams.
Changing coordinates to that form is unimodular; the GCD and both
cofactors can be computed on the one-variable restrictions and lifted
back. This does not assume that evaluating an arbitrary multivariate
polynomial at a point preserves its GCD. Different or unproved
coordinates use the previous path.

## Five-second measurements

The workloads are `gcd_univariate` and `gcd_multivariate` in
`just/mathematica_sweeps.py`. The univariate `n` denotes the degree of
the planted common factor (input degree `2n`); multivariate `n` is the
power of the translated linear form. Release binaries from `b4fff6c9`
and the same revision with both changes alternate order, three fresh
processes per implementation and size, no warmup or disk cache. The
five-second watchdog includes setup and output; the counters and wall
time cover only GCD. Mathematica 15.0.0 stored counters came from the
same workload definitions. These are local least-squares fits of log
instructions against log size, not asymptotic bounds.

| Workload | Matched sizes | Old slope | New slope | Stored Mathematica slope |
|---|---|---:|---:|---:|
| Univariate | 800, 1600, 3200 | 1.527 | 1.373 | 1.084 |
| Multivariate | 16, 20, 25 | 4.191 | 3.341 | 3.308 |

| Workload | Size | Old (M instructions) | New (M instructions) | Old → new (s) |
|---|---:|---:|---:|---:|
| Univariate | 3200 | 133.55 | 102.20 | 0.050 → 0.046 |
| Univariate | 6400 | 486.80 | 322.91 | 0.186 → 0.150 |
| Univariate | 9600 | 1050.51 | 1238.23 | 0.452 → 0.508 |
| Univariate | 12800 | 1803.97 | 1421.79 | 0.592 → 0.557 |
| Univariate | 24300 | 6464.95 | 3528.77 | 2.212 → 1.289 |
| Multivariate | 16 | 66.05 | 49.66 | 0.023 → 0.018 |
| Multivariate | 20 | 156.24 | 97.95 | 0.054 → 0.028 |
| Multivariate | 25 | 428.71 | 220.59 | 0.136 → 0.076 |
| Multivariate | 30 | 975.96 | 397.31 | 0.351 → 0.141 |

The univariate gain is not uniform: at 9600 retired instructions rose
18%, though at 24300 they fell 45%. The smaller multivariate controls
(6 and 8) used about 3% more instructions. At size 36 both multivariate
processes reached the watchdog, so there is no comparable sample there.
Fresh Mathematica multivariate calls at sizes 20, 25 and 30 produced
1.57B, 3.14B and 5.53B instructions, with coefficient-exact GCD checks;
their fit was 3.11 versus 4.52 before and 3.46 after. The local fit gap
has narrowed but not vanished. Fresh univariate reference attempts did
not finish kernel startup within budget. The original univariate fit
uses the stored points only; the extended sizes compare Verin against
its own old path, not against an extrapolated reference.

## Exact comparisons

On the actual sweep inputs, the complete printed GCD agreed with the
old binary at univariate sizes 800 through 24300 (seven sizes) and
multivariate sizes 10 through 30 (six sizes). A separately built
polynomial API driver compared the GCD and both cofactors, coefficient
for coefficient, against the old path and against the planted answers.
All five dense sizes (3200 through 24300) and all five multivariate
sizes (12 through 30) matched. The preceding wide-only prototype also
matched the old triples at 3200, 6400, 9600 and 12800.

## Retuning the dense GCD crossover

The half-GCD transform was paying its setup and padding costs before it
could beat fused small-prime elimination with packed integer division.
Compare the two eligible paths directly by forcing each dispatch in an
otherwise identical release polynomial driver. Ten sizes from 8,000
through 24,300 matched the planted divisor and both cofactors,
coefficient for coefficient. At size 9,600 the native counts were 1.104B
for the transform path and 0.489B for the packed path. The packed path
also used fewer instructions through size 16,000 in this panel. The
dispatch therefore uses the packed path through 32,768 input
coefficients, keeping the transform at the widest tested input. The
same degree-preservation and exact cofactor checks still apply.

Five alternating pairs used the public `gcd_univariate` sweep with fresh
processes, no cache or warmup, and a five-second watchdog. At size 24,300
one new invocation hit the process watchdog; comparison there uses
only the four completed pairs. Times below cover the operation, not
parsing or output.

| Size | Previous → retuned (M instructions) | Previous → retuned (s) |
|---:|---:|---:|
| 6,400 | 324 → 321 | 0.145 → 0.124 |
| 9,600 | 1,228 → 613 | 0.484 → 0.282 |
| 12,800 | 1,417 → 993 | 0.554 → 0.451 |
| 16,000 | 2,024 → 1,455 | 0.757 → 0.619 |
| 24,300 | 3,535 → 3,528 | 1.552 → 1.374 |

The original pre-transform baseline at size 9,600 was separately
paired five times with the retuned build: 1,045M versus 613M
instructions, and 0.265 versus 0.190 s. Thus the reported 18% increase
is now a 41% reduction versus that baseline. Complete printed answers
agreed on all five public sizes, and the slow test still verifies both
cofactors above the transform crossover, including a bad modular image.
