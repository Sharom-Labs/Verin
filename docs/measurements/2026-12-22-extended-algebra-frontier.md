# Wider algebra and finite-sum performance comparisons

The previous [algebra ranking](2026-12-22-algebra-gap-ranking.md) found
no reproducible wall deficit on its checked panel after the GCD changes.
This panel widens the comparison rather than counting the old censored
or semantically different cases as losses.

- **Four- and five-variable GCD.** Both engines receive expanded dense
  inputs. The divisor and cofactor are powers of independent affine
  linear forms with constants added. The two cofactors differ by one,
  so the planted divisor is maximal. Input expansion is outside the
  operation timer. Both complete outputs must equal the planted divisor
  up to a nonzero rational unit. A separate five-variable control uses
  two cofactors in independent linear forms, rather than cofactors that
  differ by one. Its degree-seven median wall ratio is 1.51 (1.764 s
  versus 1.164 s); at degree eight Verin exceeded the process cap in
  both five-variable families.
- **Gröbner bases.** Cyclic and Katsura systems use the same variable
  order and monomial order in both engines. The check compares complete
  reduced bases after making each element monic.
- **Quotient series.** The Taylor case is `log(1+x)/(1-x-x^2)`; the
  Laurent case is `exp(x)/sin(x)` at zero. Both engines include every
  term through the same order. The check compares the full truncated
  expressions, including negative powers.
- **Resultants and discriminants.** Dense inputs have integers or
  affine polynomials in a second variable as coefficients. The check
  compares the exact scalar or every coefficient of the resulting
  polynomial. The input leading coefficients are nonzero integers,
  so no parameter specialization changes the main degrees.
- **Polynomial matrices.** Dense quadratic entries and a linear column
  on the right define a solve over $\mathbb{Q}(x)$. The constant matrix
  is strictly diagonally dominant, so the determinant polynomial is
  nonzero. The check compares the full solution, verifies both original
  matrix equations, and checks that the returned nonzero guard is a
  rational multiple of the determinant. Singular specializations are not
  assigned a generic solution.
- **Definite sums.** One ladder varies polynomial degree at fixed
  integer endpoints; the other varies the upper endpoint for the exact
  sum of `1/(k^2+1)`. The endpoints are inclusive and both outputs must
  be the same exact rational scalar, not an unevaluated sum.

Each Verin invocation has a five-second process watchdog; each
Mathematica sample has a 4.5-second evaluation limit inside a five-second
watchdog. Setup and independent answer checks do not enter operation
medians. Fresh Verin processes have the result cache off, compared with
one warmed local Wolfram Engine 15.0.0 session per family, used
sequentially. The existing Gröbner and Taylor-quotient retries used the
centered-GCD revision `d224fe27`; the initial four- and five-variable,
Laurent, and sum sweeps used `dbd05c3c`. The eliminant, matrix,
quadratic-extension and independent-cofactor panels used `e78d580f`.
The [ranking](../design/mathematica-comparison.md#wider-checked-algebra-frontier)
uses the ratio of the two engine medians, not the median of trial ratios.

**Algebraic-extension factoring is a coverage gap, not a speed ratio.**
For example, `x^2-2` splits into `x-Sqrt[2]` and `x+Sqrt[2]` in the
specified quadratic extension, but it is irreducible over the rationals.
Verin returns the latter factorization and its factor operation has no
coefficient-field option corresponding to Mathematica's `Extension`.
Comparing those two calls would measure different questions. In the
quadratic-extension control, Mathematica's complete linear split
checked in all 15 trials, through degree 128 (64 products of quadratic
conjugate pairs; Mathematica median 0.208 s). The rational Verin result
did not split in any of those trials. Adding a comparable operation needs
a public number-field representation and a decision about explicit field
selection, normalization and reproducible factor output.

## Wider GCD after dense trial division

The exact leading-cancellation shortcut and the modular-image trial
quotients previously paid for sparse maps even when updating a large
fraction of a bounded coefficient box. Both now use mixed-radix
indexing for dense trials when the box fits. Bounds prevent carries
between exponent coordinates; unsupported boxes retain sparse division.
The modular trials keep canonical residues and the integer trials
bound the size of every intermediate remainder. The same complete
polynomial checks were used before and after the change.

| Family | Degree of common divisor | Exact pairs | Verin median | Mathematica median | Wall ratio, V/M | Instructions, V / M |
|---|---:|---:|---:|---:|---:|---:|
| Five variables, consecutive cofactors | 7 | 3 | 0.0343 s | 0.972 s | 0.035 | 113M / 3,114M |
| Five variables, consecutive cofactors | 8 | 3 | 0.0739 s | 1.762 s | 0.042 | 213M / 5,530M |
| Five variables, independent cofactors | 7 | 2 | 0.575 s | 0.928 s | 0.62 | 4,230M / 3,253M |
| Four variables, consecutive cofactors | 11 | 3 | 0.0487 s | 1.867 s | 0.026 | 149M / 7,604M |

The degree-11 row is from the initial dense-division build, before
adding periodic cancellation checks inside the integer update loop.
The final build had one exact confirmation at that size (0.0337 s vs
2.536 s); the other reference trials were suspended. The earlier
three-pair median is retained.

The independent-cofactor case does not reduce to a single leading
cancellation. It leads on wall time through the last checked rung but
still retires more instructions there; at degree eight the Verin process
watchdog fired, so that rung is censored. The measured work includes
exact cofactor recovery: replacing Brown's repeated multiplications and
trial divisions on this path would need a choice of reconstruction and
verification strategy for dense support, not a special case for the
planted input.

## Dense eliminants after modular reconstruction

The dense integer resultant and discriminant now evaluate Euclidean
resultants over word-size prime fields and lift to a signed integer. A
Sylvester row-norm bound determines how many primes are needed; reduced
inputs that lose degree are rejected rather than interpreted as zero
resultants. The same method can interpolate one polynomial coefficient
variable before lifting.

| Family | Degree | Exact pairs | Verin median | Mathematica median | Wall ratio, V/M | Instructions, V / M |
|---|---:|---:|---:|---:|---:|---:|
| Discriminant | 256 | 3 | 0.0437 s | 0.0929 s | 0.471 | 202M / 296M |
| Discriminant | 512 | 2 | 0.609 s | 0.711 s | 0.856 | 1,607M / 2,433M |
| Resultant | 256 | 3 | 0.0336 s | 0.0884 s | 0.380 | 136M / 213M |
| Discriminant (polynomial coefficients) | 40 | 2 | 0.0354 s | 2.195 s | 0.0161 | 95.2M / 9,729M |
| Resultant (polynomial coefficients) | 48 | 3 | 0.0678 s | 3.633 s | 0.0187 | 134M / 13,826M |

The polynomial-coefficient comparisons check the whole eliminant, not
point values. The largest rungs now checked have degree 40 and 48 in the
eliminated variable (previously 24 and 32). At the old frontiers the
new medians are 7.22 ms vs 385 ms and 10.6 ms vs 639 ms, respectively.
The Laurent quotient still leads at order 384 (2.58 s vs 4.01 s, three
complete exact checks). The Taylor quotient still leads at order 1,920
(0.207 s vs 3.267 s, one exact repeat; the two other repeat kernels were
suspended, so the original three-pair frontier is retained).

The 512-degree resultant had one exact pair (0.411 s vs 0.653 s),
not enough to move the frontier. The discriminant at 1,024 and 1,280
hit the Verin watchdog with the Mathematica side also aborting. Such
calls and kernel suspensions are excluded from medians, not counted as
losses or claimed as ties.

## Dense polynomial-matrix solve after modular reconstruction

Clear denominators row by row in the augmented matrix. At each good
field point solve all right-hand sides together, returning the determinant
and the solution multiplied by that determinant. Those outputs are minors
of the augmented matrix, so degree and coefficient bounds certify the
interpolation and signed CRT lift. The final guard uses the original
matrix determinant even if factors cancel in every solution component.
Singular field points are skipped; if an entire prime image is unusable,
the fraction-free solve remains the fallback.

| Rows | Exact pairs | Verin median | Mathematica median | Wall ratio, V/M | Instructions, V / M |
|---:|---:|---:|---:|---:|---:|
| 8 | 2 | 0.00126 s | 0.00576 s | 0.219 | 3.44M / 10.8M |
| 16 | 3 | 0.00684 s | 0.0257 s | 0.267 | 24.1M / 97.6M |
| 24 | 3 | 0.0217 s | 0.232 s | 0.0936 | 96.3M / 665M |
| 32 | 3 | 0.0468 s | 0.860 s | 0.0544 | 267M / 2,903M |

The old 24-row Verin median was 1.595 s. At 40 rows one timing pair
completed, but the exact residual check exceeded its separate cap; no
40- or 48-row result enters the checked frontier.

## Repeated versus distinct polynomial sums

At degree 32, Verin retired about 9.35M instructions in each repeated
call. Mathematica retired about 92M instructions for the first call but
only 0.62M on subsequent calls, despite the benchmark's cache clear.
Those repeats produced an apparent wall ratio of 3.69 by engine medians.
They do not establish a loss for computing a new sum.

Seven separate degree-32 controls changed both the coefficient of
`k^16` and the upper endpoint, retaining `k^32` as the leading term.
All seven exact scalars checked. The medians were 2.18 ms and 17.28 ms
(9.59M and 61.10M instructions), with a paired wall ratio of 0.125.
The distinct controls have no size axis and replace the repeated-call
ratio in the rank. The degree-64 repeated input remained unevaluated
in Verin, so it is a coverage point, not a speed point.

The rational-sum results did not show that caching pattern. Both
engines returned identical complete rationals; at the original frontier
of 512 terms the instruction counts were 23.30M and 6.59M. The original
2,048-term input lacked a checked pair.

Direct exact evaluation of the bound rational expression now avoids
constructing a new expression at each index. Small groups of fractions
accumulate in checked machine arithmetic, then reduced partial sums
combine in a balanced tree. Reducing only at the root instead inflated
the largest denominator: at 4,096 terms it took 234M instructions,
versus 126M after reducing partial sums. An undefined term or a value
outside the fast evaluator's range falls back to the ordinary fold.

| Terms | Exact pairs | Verin median | Mathematica median | Wall ratio, V/M | Instructions, V / M |
|---:|---:|---:|---:|---:|---:|
| 512 | 3 | 0.886 ms | 2.863 ms | 0.310 | 5.13M / 6.52M |
| 1,024 | 3 | 2.925 ms | 3.611 ms | 0.810 | 14.4M / 14.7M |
| 2,048 | 3 | 12.13 ms | 9.53 ms | 1.27 | 41.1M / 35.5M |
| 4,096 | 3 | 36.34 ms | 35.05 ms | 1.04 | 125.5M / 97.4M |

In the 4,096-term retry, five of seven calls produced exact pairs:
27.64 ms vs 31.16 ms. Pooling the eight exact pairs from both batches
puts the two medians at 32.69 ms and 32.53 ms, too close to resolve in
wall time. The instruction deficit persists (125.7M vs 97.5M pooled).
A repeated-run profile puts most samples in integer arithmetic during
rational reduction and combination, rather than evaluating the summand. Further investment
needs a shared arithmetic design decision: improve portable large GCD
and exact division, or extend the optional native integer backend to
cover rational reduction with equivalent cancellation and resource
limits. Recognizing this particular denominator would not address that
cost for general rational sums.
