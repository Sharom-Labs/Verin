# Exact linear algebra near one Mathematica second

Baseline: `25b0aacb`, which includes `ed0175b0` and its successors.
This pass complements the earlier exact determinant, solve, and spectrum
measurements. It covers rational (common and mixed denominators), Gaussian,
and univariate polynomial inverses; characteristic polynomial; rank and null
space; and a fully symbolic determinant with a distinct scalar in each entry.
Hermite and Smith normal forms are not implemented by the current engine, so
there is no comparison for them.

## Method

Reuse Wolfram Engine 15.0.0 wall times and retired instructions from the
Mathematica scaling sweeps. Choose a measured dimension near one Wolfram
second, bracket it where adjacent stored points are available, and time
only missing reference points. Do not interpolate through a method change:
for example, mixed-rational inverse goes from 0.574 s at 64 to 3.611 s at 68.
The synthetic deficient-matrix rank/null-space and rational-similarity
characteristic-polynomial families are controls, separate from the
suite- and corpus-derived ladders. The latter scale fixed seed matrices
using repeated blocks and seeded row/column mixing; they are not arbitrary
random matrices of the same size.

Verin measurements are release engine-only wall time and retired
instructions, excluding input construction, printing, and exact result
checks. The cache was off. Paired results alternate cold processes,
reporting the median of three per side. Reference wall times come from
stored sessions unless indicated, not these A/B pairs: use the wall column for locating
the comparison scale, and the paired counts and times for judging changes.

Each checked result was validated independently using exact arithmetic:
inverse products, rank, the dimension and independence of the null-space
basis and its zero residual, characteristic polynomial (including its sign
convention), and symbolic determinant specialization. Polynomial inverse
checks specialize at an exact point; they are not a proof at every point.
The size-10 determinant was timed without traversal, then rerun and
checked at the stored rational point. The baseline hit a 10 s process
cap even without traversal; the Wolfram size-10 row is a single stored
sample, not a median of repeated runs.

## Reference anchors

Entries with one Verin value are baseline measurements, not an A/B claim.
Instruction ratios are Verin divided by Wolfram, at the same dimension.

| Sweep | Size | Wolfram s | Verin s (baseline / changed) | Instruction ratio (baseline / changed) |
| --- | ---: | ---: | ---: | ---: |
| `determinant_symbolic` | 10 | 1.538 | cap / 3.335 | — / 0.92× |
| `determinant_polynomial` | 120 | 0.722 | 0.458 | 0.11× |
| `inverse_rational` | 122 | 1.453 | 0.717 / 0.688 | 0.25× / 0.25× |
| `inverse_rational_mixed` | 64 | 0.574 | 1.549 | 0.41× |
| `inverse_polynomial` | 27 | 0.774 | 0.394 | 0.41× |
| `inverse_gaussian_dense` | 32 | 0.759 | 0.309 | 0.19× |
| `suite_charpoly` | 120 | 1.307 | 0.082 | 0.02× |
| `corpus_charpoly` | 108 | 0.995 | 0.081 | 0.02× |
| `suite_rank` | 400 | 1.124 | 2.443 / 1.634 | 0.64× / 0.30× |
| `corpus_rank` | 450 | 1.321 | 2.944 / 2.211 | 0.45× / 0.21× |
| `suite_nullspace` | 300 | 0.921 | 1.645 / 1.382 | 0.47× / 0.40× |
| `corpus_nullspace` | 420 | 0.885 | 5.631 / 2.462 | 0.72× / 0.36× |
| `matrix_rank_exact` | 121 | 0.268 | 0.011 | 0.04× |
| `matrix_null_space_exact` | 120 | 0.234 | 0.137 | 0.65× |
| `matrix_charpoly_exact` | 64 | 0.659 | 0.052 | 0.04× |

## Largest measured losses and the changes

- **Symbolic determinant:** A square-free expansion with unit coefficients
  and a private factor per entry can enumerate and order its signed
  supports directly. It now has a separate output-size bound, rather than
  being charged for all the prefix minors it never builds. Other
  polynomials still obey the prefix-minor work cap. The symbolic ladder
  at sizes 7, 8, 9, 10 has Wolfram times 0.010, 0.024, 0.063, 1.538 s;
  the corresponding baseline times are 0.002, 0.02, 0.25, and a cap.
  Size 10 finishes in 3.33 s and retires 5.66B instructions in the revised
  path. Explicit expansion still has factorial output for fully distinct
  entries; this is a better output-sensitive route, not a polynomial-time
  expanded determinant algorithm.
- **Exact rank:** For large nontrivial certificates, use densely stored
  30-bit prime images and rectangular panels even when a panel skips a
  column or ends with fewer pivots. The trailing update reduces once per
  dot product rather than once per product. More small prime images are
  needed; they still certify rank by the same strict Hadamard bound on
  the product of *distinct* primes. Full-rank shortcuts and the small
  image path remain unchanged.
- **Exact null space:** Verify wide residuals with signed integer digit
  planes. Exact word-size dots plus carries replace per-product arbitrary
  precision allocation when the input entries fit the size bound. With
  wider entries, keep the original exact integer residual. This does not
  change which basis or pivot profile the engine accepts.

| Sweep | Size | Wolfram s | Paired Verin s before → after | Paired instructions (billions) | Wall speedup |
| --- | ---: | ---: | ---: | ---: | ---: |
| `suite_rank` | 200 | 0.130 | 0.240 → 0.182 | 0.927 → 0.553 | 1.32× |
| `suite_rank` | 280 | 0.351 | 0.783 → 0.540 | 3.172 → 1.690 | 1.45× |
| `suite_rank` | 400 | 1.124 | 2.443 → 1.634 | 11.509 → 5.464 | 1.49× |
| `corpus_rank` | 216 | 0.062 | 0.243 → 0.211 | 0.967 → 0.590 | 1.15× |
| `corpus_rank` | 300 | 0.215 | 0.592 → 0.568 | 3.203 → 1.730 | 1.04× |
| `corpus_rank` | 420 | 0.672 | 2.351 → 1.730 | 11.011 → 5.304 | 1.36× |
| `corpus_rank` | 450 | 1.321 | 2.944 → 2.211 | 14.506 → 6.892 | 1.33× |
| `suite_nullspace` | 300 | 0.921 | 1.645 → 1.382 | 6.706 → 5.713 | 1.19× |
| `corpus_nullspace` | 216 | 0.118 | 0.632 → 0.318 | 2.147 → 1.041 | 1.99× |
| `corpus_nullspace` | 300 | 0.352 | 1.815 → 0.758 | 5.968 → 2.851 | 2.39× |
| `corpus_nullspace` | 420 | 0.885 | 5.631 → 2.462 | 18.198 → 8.971 | 2.29× |

Log-log wall/instruction slopes over the repeated sizes in the paired table:
suite rank 3.35/3.63 → 3.17/3.31; corpus rank 3.48/3.68 → 3.20/3.34;
corpus null space 3.29/3.21 → 3.08/3.24. These are local scaling fits,
not asymptotic exponents. At the stored anchors the improvements do not
remove the wall lag for generic symbolic expansion or dense deficient
rank/null space. Mixed-rational inverse also remains a wall-time loss
at 64, despite retiring 41% of the Wolfram instructions at the same size.
The other inverses and characteristic polynomials had no comparable loss
near the chosen anchors and were left unchanged.

## Small controls

Five alternating processes per side, 30 in-process measurements per
process after discarding the first. Median instruction counts changed by
less than 0.3% for rank, null space, rational inverse, and symbolic
`Det` at sizes 5 and 6. Paired warm wall medians for the size-5 null
space and inverse and the size-5/6 determinants did not increase. The
size-5 rank wall median varied at the 10–20 μs scale despite unchanged
instruction counts and unchanged small-matrix elimination; cold wall
medians were 44 and 42 μs in the initial A/B pair.

## Remaining reference points

No existing Wolfram observation was rerun. Missing points were attempted
at nice priority, with 10-second limits per expression and a 30-minute
budget for new Wolfram work. Fresh-script and persistent attempts at
synthetic rank sizes 144, 192, and 224 did not return samples; the kernel
was observed suspended, so these are not operation timeouts or evidence
of a crossover. Attempts were stopped with less than 11 minutes charged,
including kernel startup. The stored reference anchors above remain valid.
The unmeasured synthetic controls and the mixed-rational inverse interval
must not be extrapolated from these attempts.
