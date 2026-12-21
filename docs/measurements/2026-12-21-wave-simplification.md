# Wave simplification on captured inputs

This is the wave subset of the [fixed panel](../../benchmarks/mathematica/real-simplify.json): 43 expression/domain/strategy pairs containing a circular, hyperbolic, or exponential call. The fixtures come from captured application and library calls, not synthetic identities. Compare passes against `Simplify` and search against `FullSimplify` with the same 9.8 s budget. `TrigReduce` and `TrigExpand` are structural comparators, not drop-in equivalents to a simplifier with domain preservation. Include output leaf counts, and show guards separately; a smaller unguarded constant can be wrong on the source domain.

## Changes

- Before descending into a wide rational expression, try a guarded zero in exponential coordinates. Affine combinations of total composite phases share coordinates without assuming identities about those phases. Positive rational square roots contribute only the exact relation `t² = q`. Reduction in those coordinates is just monomial arithmetic, not a Gröbner search. This zero shortcut matches the guards syntactically to the source’s inverse bases; the ordinary equality checker retains its narrower general exponential scope.
- Lower a shared reciprocal once in the Euler reader rather than repeatedly multiplying its denominator through a sum. At the root, try exact rational cancellation before local rewrites make the common coefficients look different. Cancellation leaves the original guard.
- For quotients over multiple circular or hyperbolic angles, propose the quotient at the sum of phases. The independent Euler checker has to prove the value and both domain inclusions; it does not accept the shape of the expression as evidence. The contraction retains poles at the individual phases as well as the intrinsic pole at the recovered phase.
- Reduce affine radicands on the circle before exploring equivalent forms. An independent coefficient reader checks equal diagonal terms and a zero cross term and verifies the retained constant and affine coefficients. The principal root stays on the same branch. An opaque phase may disappear only when its application is total, not merely because the head’s codomain is finite.

No new option or API is added. In particular these bounded coefficient relations are not algebraic-extension factoring. A separately approved factor option could accept an explicit algebraic extension of the rational coefficient field (and specify its embeddings), rather than inferring an extension and changing the default rational factorization contract.

## Paired release measurements

Control: `74204acb`; candidate: `78c93de3`. Three timed calls after a warm-up, with native revision order alternated by case. Times exclude parsing and printing. The `Simplify`/`FullSimplify` time rankings use the seconds stored in the fixture; the rerun supplies an independent time comparison and evaluated Wolfram leaf counts for all four operations. Reported leaf counts cover the value only, not explicit conditions. The 9.8 s row is censored at the search cap. The structural rankings do not claim a common domain or an identical operation.

| Ranking group | Control above reference | Candidate above reference |
|---|---:|---:|
| `Simplify`/`FullSimplify` time (stored) | 8/43 | 1/43 |
| `Simplify`/`FullSimplify` time (rerun) | 7/43 | 1/43 |
| `Simplify`/`FullSimplify` value leaves | 24/43 | 19/43 |
| `TrigReduce`/`TrigExpand` time (structural only) | 43/86 | 35/86 |
| `TrigReduce`/`TrigExpand` value leaves (structural only) | 7/86 | 6/86 |

The largest targeted control gaps, ordered by stored relative time where applicable (times in ms):

| Capture / strategy | Verin control → candidate | Mathematica, stored / rerun | Verin leaves → leaves | Candidate guards |
|---|---:|---:|---:|---:|
| `ee4a6b1e` search | ≥9,800 → 2.61 | 10.56 / 10.26 | 273 → 1 | 6 |
| `99aafe73` passes | 23.77 → 0.051 | 0.155 / 0.542 | 1 → 1 | 1 |
| `99aafe73` search | 21.17 → 0.046 | 0.164 / 0.563 | 1 → 1 | 1 |
| `877927ca` search | 113.89 → 0.383 | 2.07 / 4.59 | 1 → 1 | 0 |
| `7c34b394` search | 333.26 → 4.68 | 21.59 / 106.20 | 143 → 5 | 3 |
| `69439894` search | 18.99 → 0.496 | 2.84 / 5.95 | 91 → 1 | 6 |
| `2773713f` search | 18.41 → 0.621 | 3.10 / 3.81 | 236 → 1 | 4 |
| `e0f000dd` search | 1.98 → 0.723 | 3.25 / 4.26 | 54 → 1 | 5 |

An offline Wolfram audit found exact value equality on these eight rows and independently found an excluded source pole for each of the seven guarded rows. The observed pole is not the proof of domain equality: the in-engine exact checker retains every original inverse base in the zero shortcut and proves both domain inclusions in angle contraction.

The remaining largest value gaps are `44ba894f` (85 and 79 leaves versus Mathematica’s unguarded zero, which fills a source pole), `fcda7a78` (50 versus 17), `8195828d` (48 versus 17), and `b8234d17` (65 versus 27). The last three are mixed special-function/rational cases, not failed pure trigonometric contractions. The largest remaining structural timing ratios are `be6492b0` against `TrigReduce` (456×), `08f01f2c` against `TrigReduce` (110×), and `be6492b0` against `TrigExpand` (97×); the specialized operations do not do the full checked simplifier’s work. The one slower `Simplify` pairing is the reciprocal tangent residual `ecf6ea0c` (0.239 vs 0.115 ms in the rerun; Verin’s retired instructions decreased from 484k to 478k).

Across 24 small passes/search controls, all values and guards were unchanged. Six interleaved rounds of 25 measurements gave a median instruction ratio of 0.999. The largest one-run increase, 3.7% for searching `sin(x)+sin(y)`, was 0.3% in the independent paired run; there was no repeatable material slowdown. Sub-millisecond wall ratios were variable under contention and are not claimed as speedups.

`just test-changed main`: 1,446 regular tests passed. Four focused wave tests, 115 focused Python tests against a rebuilt extension, `cargo fmt --all --check`, and workspace Clippy with all targets and warnings denied passed. Full rankings, samples and audit are local in `target/clock-gaps/wave-settled-ranking.txt`, `wave-{native,reference,ranked,audit,controls}.jsonl`.

## Checked quadratic allocations

The affine circle checker now squares diagonal coefficients directly and
skips zero coefficient products. Homogeneous inputs do not build affine
terms, but the checker still verifies the cross coefficient, equal
quadratic coefficients, and the totality of the shared phase.

For `squared_linear_circular_coordinates_simplify_without_search`, five
alternating runs of each complete regular simplification test binary gave
**1,363 allocations on `11a8c1cb` and 1,361 after the fix** in every run.
The failed revision used 1,448 allocations. Seven isolated pairs also
favored the fix (1,659 → 1,657); the higher absolute counts there include
first-use work from running the test in a fresh process.
