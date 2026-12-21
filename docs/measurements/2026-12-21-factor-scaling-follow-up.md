# Factoring and simplification near one second: scaling follow-up

## Selection and checks

Compare the release build of `32f746b0` with candidate `14cf961c`, using the
same registered inputs and the stored Mathematica 15.0.0 observations.
Rank completed anchors near one second (0.75–1.5 s) by Verin wall time
as a fraction of Mathematica wall time. Include surrounding rungs for
scaling. The native watchdog is five seconds from process launch; only
completed answers contribute operation time. Apply the same five-second
cutoff to the stored reference: retain completed observations under the
cutoff and never assign a numeric time to a timeout. No new Mathematica
session was run, so the two sides were not measured concurrently.

The raw scan covers the [stored factoring sweeps](../../benchmarks/mathematica/sweeps.json),
checked [univariate](2026-12-21-large-univariate-factorization.md) and
[multivariate](2026-12-21-multivariate-factor-gcd-scaling.md) calibrations,
the [surd and shifted-angle ladders](2026-12-21-simplify-near-second.md),
and the [fixed real simplification fixture](2026-12-21-real-simplification.md).
A time for simplification is not proof of matching definedness: in
particular, shifted-angle results
agree on the source domain but Mathematica extends it. Real fixture rows
without a same-domain audit are diagnostic only. Fixed real cases have no
independent size parameter from which to estimate a scaling exponent.

Dense univariate factoring at size 900 was the slowest near-second anchor.
Dense multivariate factoring was already faster at size 29, but grew faster
than the reference. Those were the two factoring targets. Swinnerton–Dyer
size 7 is below the band in the stored reference; size 8 has no paired
reference. Neither justifies a new near-second claim. No comparable
simplification workload in the anchor band trailed the reference in the
initial scan.

## Near-second ranking

These ratios rank by the baseline wall fraction, before checking whether
results are comparable. The shifted-angle and fixed-corpus rows serve as a
screen, not as speed claims; the fixed-corpus IDs are prefixes of the IDs
in the fixture. In particular, `1da36ef2` has a recorded domain extension.

| Rank | Workload | Mathematica (s) | Baseline / Mathematica | Candidate / Mathematica |
|---:|---|---:|---:|---:|
| 1 | Dense univariate, 900 | 0.986 | 0.570577 | 0.104497 |
| 2 | Dense multivariate, 29 | 1.270 | 0.028255 | 0.013318 |
| 3 | Shifted angles, search, 224 † | 1.011 | 0.002119 | 0.002137 |
| 4 | `326bb540`, search † | 0.974 | 0.001545 | 0.001529 |
| 5 | Shifted angles, passes, 128 † | 1.391 | 0.000830 | 0.000858 |
| 6 | Surd square, passes, 19 | 1.058 | 0.000778 | 0.000770 |
| 7 | `15927cf6`, search † | 0.829 | 0.000363 | 0.000373 |
| 8 | `1da36ef2`, search † | 0.972 | 0.000294 | 0.000299 |
| 9 | `a6b764cf`, search † | 0.864 | 0.000041 | 0.000037 |
| 10 | `edaceb49`, passes † | 0.766 | 0.000034 | 0.000038 |
| 11 | `a6b764cf`, passes † | 0.829 | 0.000019 | 0.000026 |

† Diagnostic timing. No simplification algorithm change was needed for
this comparison: the eligible surd family already led on time and slopes.

## Scaling results

The dense univariate anchor fell from **563 to 103 ms** (Mathematica:
986 ms) and the dense multivariate anchor from **35.9 to 16.9 ms**
(Mathematica: 1,270 ms). Both fitted slopes now lead at the measured widths.

| Family | Size | Seconds: baseline → candidate / Mathematica | Million instructions: baseline → candidate / Mathematica |
|---|---:|---:|---:|
| Univariate | 320 | 0.02411 → 0.01610 / 0.15700 | 330.75 → 212.61 / 1937.00 |
| Univariate | 480 | 0.08651 → 0.03448 / 0.25300 | 1205.34 → 474.65 / 2881.00 |
| Univariate | 720 | 0.23213 → 0.06534 / 0.46300 | 2975.50 → 1038.17 / 6584.00 |
| Univariate | 900 | 0.56259 → 0.10303 / 0.98600 | 7733.89 → 1781.18 / 12908.00 |
| Multivariate | 21 | 0.00993 → 0.00560 / 0.37731 | 122.63 → 67.08 / 974.66 |
| Multivariate | 25 | 0.01918 → 0.00922 / 0.30641 | 245.68 → 116.54 / 1936.93 |
| Multivariate | 29 | 0.03588 → 0.01691 / 1.26983 | 437.55 → 193.67 / 3240.37 |

| Family | Widths | Wall slope: baseline → candidate / Mathematica | Instruction slope: baseline → candidate / Mathematica |
|---|---|---:|---:|
| Dense univariate | 480, 720, 900 | 2.91 → 1.72 / 2.08 | 2.87 → 2.08 / 2.34 |
| Dense multivariate | 21, 25, 29 | 3.97 → 3.41 / 3.62 | 3.94 → 3.28 / 3.73 |
| Surd squares, passes | 18, 19, 20 | 1.76 → 1.51 / 2.31 | 2.07 → 2.05 / 2.14 |
| Surd squares, search (below band) | 4, 5, 6 | 1.95 → 1.72 / 4.79 | 2.29 → 2.24 / 4.94 |
| Shifted angles, passes † | 16, 64, 128 | 0.90 → 0.91 / 1.57 | 1.03 → 1.04 / 1.60 |
| Shifted angles, search † | 192, 224, 256 | 1.23 → 1.30 / 2.88 | 1.18 → 1.20 / 2.83 |

The preceding shuffled timing round gave candidate wall/instruction slopes
of 1.70/2.08 (univariate) and 3.31/3.28 (multivariate), below the same
references. The locally faster wall slope for the factoring kernels
should not be extrapolated; finite differences in the selected primes and
factor degrees affect the univariate curve, and sub-millisecond
simplification measurements are sensitive to timing noise.

## Changes

- Compute Hensel Bézout rows by applying each quotient digit to the remainder
  and its two source rows together. For the small-prime, bounded-degree
  lift, exact word accumulators delay reduction until the end of each step.
  The general extended GCD remains available outside that range. Reuse a
  degree-preserving square-free image in the small-field GCD's fast range
  instead of first running an integer GCD with a large modular image.
  Small inputs divisible by `x` keep their cheaper existing path. If none
  of the cheap images qualifies, keep Yun's decomposition, including its
  multiplicities. If the good image has a simple zero root, remove it
  from both the integer polynomial and the image before recombination.
- Wide Berlekamp panels solve the triangular top block before sweeping the
  coefficient tail. At small primes, centered byte lanes hold bounded
  partial sums and reduce memory traffic. Reduce those sums in bulk before
  their word bound is reached. Apply the same batched update to the shifted
  divisor in a Frobenius step, and batch triangular reconstruction of a null
  vector. Small-modulus long division accumulates bounded word products and
  reduces only when a leading coefficient or the final remainder is read.
- A contiguous prefix of installed pivots cannot change while reducing more
  columns. Large Frobenius matrices reduce a tile against that prefix in
  parallel, then finish the columns and install new pivots in their original
  order. Serial runs keep the same pivot and factor order without the
  parallel work buffers.
- For low-precision recombination, multiply the smallest-degree lifted
  factors first using bounded word convolution. Prioritize compatible
  constant-coefficient subsets whose first few reconstructed coefficients
  are small. This changes trial order, not the exclusion proof. A trial
  must divide the source exactly, and unproven factors still go through
  the existing certified recombination or the full-precision fallback.
  After exact division, carry the corresponding lifted leaves into each
  child. Hensel uniqueness identifies these leaves with the child's lift.
  A residue test against all signed divisors of `lc(F) * F(0)` can exclude
  every proper partition at short precision. If it cannot, try exact
  division or fall back to the ordinary child factorizer.
- In a proven common linear coordinate, expand each homogeneous component
  once using multinomial coefficients instead of multiplying the same
  prefixes during Horner substitution. Compare the proportional derivative
  streams exactly, then check the factor product in the univariate
  coordinate before substitution. This is an exact check of the original
  product because both the input and the lifted factors are polynomials in
  that coordinate. Integer and rational primitive-part conversions also
  avoid unit scaling and stop the content GCD at one.

## Reproduction

Build with `cargo build --release --locked -p verin-benchmarks --example sweep`
at each revision and keep the two executables separately.
Generate `factor_univariate` and `factor_multivariate` requests with
[`mathematica_sweeps.py`](../../just/mathematica_sweeps.py) and simplification
requests with the registered [ladders](../../just/mathematica_simplify_ladders.py)
and [fixture](../../benchmarks/mathematica/real-simplify.json). Replay with
`repeats=1`, `warm_up=false`, `VERIN_CACHE=off`, and a five-second process
watchdog, alternating build order. The measured region excludes setup,
input expansion, and output printing. Subtract the reported counter floor
from retired instructions. Fit the slope by least squares of log measurement
against log width on the identical three rungs per family. These are local
slopes, not claims about asymptotic complexity.

Check the entire univariate product coefficient by coefficient and match
its factor degrees to the earlier independent results. For the multivariate
family, compare every coefficient of each substituted factor, then multiply
back in the common coordinate. Match the degrees to the cyclotomic factors
of `t^n+1` and the Eisenstein polynomial `t^n+2`. For the simplification
ladders, require the complete principal square root or the scalar and all
original nonzero conditions, as applicable.

The recorded panel took the median of 13 single-sample processes per
build and rung (shuffled rung order, alternating builds), or five per
build for the fixed fixtures. All 884 factoring and ladder observations
passed their checks with no cap or error; all 60 fixed-fixture
observations completed with identical native values and conditions
between builds. The preceding 11-process-per-build panel also passed
the ladder and factoring checks.
