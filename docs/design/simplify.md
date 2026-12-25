# Simplify

The approved parts come from the symrs pages (`simplify-expand.md`, `limits.md`
on budgets, `holes.md`, `methods/simplify-all.md`) and Verin's decisions
(guards keep lost definedness, partial results live in values, `method=`
says how). Everything marked **proposed** is listed in
[open questions](open-questions.md#simplify-2026-12-17).

## The operation

`simplify(expression, method=None, method_exclude=None, strategy="passes",
budget=None, cost=None, method_custom=None, checked=False)` (declared in `crates/declarations/src/areas/simplification.rs`;
Rust `ctx.simplify(e, SimplifyOptions { .. })`, C and Python generated).

- `method`: absent (or `"auto"`) selects every built-in method. A family
  name selects its methods, a dotted name one; a list means "all of these";
  order and overlap never matter. `"all"` selects only built-ins when custom
  methods are supplied; an omitted selection includes the supplied methods. An empty list, an unknown name (with a
  "did you mean" suggestion), or an exclusion that leaves nothing raises
  `InvalidArgument`. As approved, except the default's name (`"auto"`, not
  symrs's `"all"`; see open questions).
- `method_exclude`: removes methods after expanding names; exclusion wins.
- `strategy`: `"passes"`, `"search"`, or `"portfolio"` (see below).
- `budget` (**approved 2026-12-18**): a `datetime.timedelta`, or a dict
  with `time` (duration), `memory` (tracked engine bytes), or both. In C,
  pass time in seconds (an exact integer or rational); in Rust use
  `Budget::Time`, `Budget::Memory`, or `Budget::Both`. A numeric work
  budget is not accepted. With no caller limit, simplify runs to its
  strategy's own stopping rule; there is no default work, time, or memory
  cap. An explicit operation budget returns the best result reached as an
  incomplete answer (`is_complete()` is false). It prints as
  `incomplete("time limit", simplify(best))` or the corresponding
  `"memory limit"` marker, and can be evaluated to continue. The existing
  report still exposes the best form and says
  `budget_exhausted`. The memory budget is checked
  at simplification checkpoints, not on each allocation. Workspace
  limits and cancellation still flow through the existing run context.
- Plain `simplify` returns the expression. `e.simplify.report()` takes the
  same options and returns the result, the timed diagnostic steps, and
  whether the budget ran out. A rejected step has no `after` expression.
  `minimum_evidence=` requests independent evidence for the result and the
  accepted steps; without it, the report contains only the trace. Sampled
  agreement does not meet `"proved"` or `"checked"`. The Rust engine also
  has `verin_simplification::simplify_with_report`; recording the plain
  operation gives the certificate (below).
- In C the report is an owned `verin_value` list: result, list of steps,
  elapsed nanoseconds, budget-exhausted flag, and optional evidence. A step
  contains method, rule, before, optional after, before and after sizes,
  elapsed nanoseconds, accepted flag, conditions, and optional evidence.
  Evidence contains level, scope, method, and elapsed nanoseconds. Free
  the report with `verin_value_free`; the items it owns are borrowed.

## Methods

The registry is `crates/simplification/src/methods/mod.rs`: one line per
method (name, family, description, function, applicability). A method
looks at one part and may propose a rewrite with the theorems it cites and
the side conditions the facts proved. Later algorithms plug in by adding a
module and a line.

| Name | Status | What it does | Lean theorems (`Verin.Rules.`) |
|---|---|---|---|
| `trig` | built | Includes both members below and fixed-shape contractions for real angles (cosine quadruple angle and hyperbolic exponential and angle identities). The extra contractions require exact checking. | Euler-coordinate checking |
| `trig.matching` | built | `sin² = 1 − cos²` and the reverse (any even power, multiplied out), the same for `sinh`/`cosh`, power reduction `sin², cos² → cos 2u`, `sin·cos → sin(2u)/2` (also hyperbolic), `sin·cos⁻¹ → tan` | `simplifySinSquare`, `simplifyCosSquare`, `simplifySinSquareHalf`, `simplifyCosSquareHalf`, `simplifySinhSquare`, `simplifyCoshSquare`, `simplifySinCos`, `simplifySinhCosh`, `simplifyTan` |
| `trig.fu` | built; bounded chains | Circular square reduction, double and triple angles, angle-sum contraction and expansion, product-to-sum and sum-to-product, and a guarded Morrie contraction. Intermediate forms may grow; the final candidate must shrink and pass an independent check. Does not transform hyperbolic functions. | Euler-coordinate checking for affine angles, otherwise sampled agreement |
| `uncommon_trig` | built | Unfolds haversine-family definitions when the result is smaller and passes the same independent checks. Does not introduce uncommon functions. | Euler-coordinate or sampled checking |
| `powers.combine` | built; local search move | `exp(a)^m·exp(b)^n → exp(m·a + n·b)` (integers `m`, `n`); `x^a·y^a → (x·y)^a` for nonnegative real `x`, `y`; factor a sum of exponentials with a shared part and rational shifts when the chosen cost decreases | `simplifyExpAdd`, `simplifyExpFactorSum`, `simplifyMultiplyPower` |
| `powers.denest` | built; local search move | `(x^a)^b → x^(a·b)` for positive real `x`, real `a`; `√(x²) → |x|` for real `x` | `simplifyPowerPower`, `simplifySquareRootSquare` |
| `logs` | built; local search moves | `c·log a + c·log b → c·log(a·b)` when every argument but one is a positive real; `exp(Σ cᵢ log xᵢ + r) → Π xᵢ^cᵢ · exp(r)`, with `xᵢ ≠ 0` as a guard unless the facts prove it | `simplifyLogAddPositive`, `simplifyExpLog` |
| `rational` | built; whole-tree pass and local distribution moves | rational normalization of a whole arithmetic tree: `cancel` where it divides (holes kept as guards), `factor` for a sum without division. Closed denestable surds can reduce in a small exact multiquadratic field; inverses require nonzero norms. | none (exact algebra) |
| `components` | built; initial rule set for review | `√(z·conjugate(z)) → abs(z)` for finite scalar `z`, including zero; neither side drops the argument’s definedness | `simplifyConjugateNorm` |
| `piecewise` | built; initial rule set for review | Zip binary sums and products with identical ordered piecewise tests, using strict scalar arithmetic on corresponding branches. Leave unmatched tests and unproved instances in place; never form a cross-product of branches. | `piecewiseZipStrict` |
| `radicals.denest` | built; initial rule set for review | Real quadratic surd denesting with exact integral coefficients: `√(a + b√c)` for `a,c > 0` and a nonnegative square discriminant `a² − b²c`. The result is the nonnegative root, including the sign when `b < 0`. Also factor positive rational surd sums in a radicand by pairing terms with a common ratio. | `simplifyRadicalPositiveSquare`, `simplifyRadicalFactorPairs` |
| `radicals.rationalize` | built; initial rule set for review | `1/(a + b√c) → (a − b√c)/(a² − b²c)` for closed integer coefficients, `c > 0`, and a nonzero norm; verify the inverse by multiplication. | `simplifyRadicalInverse` |
| `kronecker` | built; initial rule set for review | The Kronecker equality indicator `kronecker_delta(a,b)` has values 0 or 1 on finite scalar indices. Fold the symbolic diagonal when its index is a bare symbol, and drop positive integer powers without dropping the indices or their definedness. | `kroneckerDiagonal`, `kroneckerPositivePower` |
| `gamma.recurrence` | built; initial rule set for review | `gamma(x+1)/gamma(x) → x` for finite complex `x` retaining the nonpositive integer poles. For proved natural `n`, `factorial(n)/n → gamma(n)` and `factorial(n)/gamma(n) → n` retain the pole at zero. | `simplifyGammaRatio`, `simplifyGammaRatioOffPoles`, `simplifyFactorialOverArgument`, `simplifyFactorialOverGamma` |
| `gamma.reflection` | built; initial rule set for review | `gamma(x)·gamma(1−x) → π/sin(πx)` when `0 < x < 1` is proved | `simplifyGammaReflection` |
| `gamma.duplication` | built; initial rule set for review | `gamma(2x)·2^(1−2x)·√π → gamma(x)·gamma(x+1/2)` for positive real `x` | `simplifyGammaDuplication` |
| `bessel` | built; initial rule set for review | For integer order, normalize negative orders and negative arguments with their parity signs; contract the sum of adjacent orders scaled by their common argument. The unscaled sum contracts only if the common argument is provably nonzero. | `besselJNegativeOrder`, `besselJNegativeArgument`, `besselJScaledOrders`, `besselJAdjacentOrders` |
| `terms` | **proposed** | collect terms sharing a factor: `a·x + b·x + c → c + x·(a + b)` | none (ring identity) |

Simplify theorems are in `lean/Verin/Rules/Simplification.lean` and
`lean/Verin/Rules/Piecewise.lean`, proved against
Mathlib (the file compiles; it was checked with Lean v4.36.0 and the
project's Mathlib). The bounded Fu implementation is not a transcription of
all published Fu chains.

Examples (`crates/simplification/tests/simplification/methods.rs`):

| Input | Result |
|---|---|
| `3·sin(x)² + 3·cos(x)² + y` | `y + 3` |
| `cos(x)² − sin(x)²` | `cos(2·x)` |
| `sin(x)/cos(x)` | `tan(x)` |
| `log(p) + log(y)`, `p` positive | `log(p·y)` |
| `log(x) + log(y)`, complex | unchanged (false at `x = y = −1`) |
| `exp(2·log(x))` | `x²  (x ≠ 0)` |
| `√(t²)`, `t` real / `√(z²)` complex | `|t|` / unchanged |
| `(x² − 1)/(x − 1)` | `x + 1  (x ≠ 1)` |
| `x² + 2x + 1` | `(x + 1)²` |

## Validity and conditions

A rewrite fires only where its conditions are proved from facts (declared
domains, or `.assume`); a missing fact means the part is left alone, never
rewritten with a guessed branch. A rewrite that would define the result at
more points carries the lost definedness as a guard (Verin's holes:
`x + 1  (x ≠ 1)`), so the result equals the input wherever the input is
defined and is undefined exactly where the input is. The input's own guards
are kept on the result. Conditions are never added to restrict where a
rewrite applies (that would make the result undefined where the input is
defined).

## The size measure

"Simpler" is a weighted operation count per occurrence (see
[`operation_count`](rewriting.md)): a guarded value counts its value only.
A rewrite is kept only when it makes this whole number strictly smaller,
so the passes stop. By default, an exponential counts as two operations
and an uncommon trigonometric call counts as three. A binomial `c*x + c`
with a repeated positive nonunit integer coefficient counts one extra,
so it can give up that redundant coefficient to an enclosing product.
This does not change `operation_count`. `cost=` can override per-function weights (use `cost={exp: 1}` to
count `exp` as one operation) or supply a callable returning a nonnegative
integer for each expression it measures.
The same measure must still decrease on an accepted pass. Callable costs and
explicit time or memory budgets are not memoized as operation results.
The shared workspace `memory_limit` is the same sampled process resident
memory cap used by other operations, independent of the simplify-local
tracked-engine budget. Long scans check the enclosing run inside a rule,
so the shared time, memory and cancellation limits need not wait for a
whole proposal to complete. A workspace limit
interrupts even when the operation budget expires at the same moment. An
interrupted `.lazy()` call can be forced again; the duration is per attempt.
Completed passes store the current best expression without a work counter.

## Strategies and the budget

- **Passes** (`engine.rs`): a bottom-up sweep over the expression (each
  distinct part once per sweep); at each part every selected method
  proposes, the smallest proposal strictly smaller than the part wins
  (earlier method on ties), and the part is tried again. Sweeps repeat
  until one no longer shrinks the whole; a sweep that does not shrink the
  whole is discarded with its steps. The result is a fixed point:
  `simplify(simplify(e)) = simplify(e)` (property test).
- **Search**: after the passes, seed an e-graph with both the input
  and the passes' result. With the default measure, a much smaller pass
  result can instead seed the graph alone; a unary call on an exact
  number qualifies after a smaller contraction. This is a search heuristic,
  not a claim of optimality. Apply local checked rules admitted by the selected
  methods and rebuild equivalent parents through congruence. Each round
  takes a snapshot of the alternatives after the local proposals. One
  rebuilt form per node can travel up enclosing calls immediately, so a
  local change can reach the root through several wrappers. Other rebuilt
  alternatives enter the next round's frontier, rather than generating
  combinations in the round that created them. With the default cost,
  a wide class offers its cheapest representatives of distinct outer
  forms for congruence; the graph still retains the other equalities. Search checks a whole
  candidate against the passes' result
  only when it is cheaper than the incumbent; that check is still required
  before publishing it. It never calls the heavy pass
  algorithms: even distribution is one local rule, not `expand`. Built
  rules cover circular angle expansion, product/sum rules, the supported
  trig, power, log and component identities, and local ring distributivity. Stop at
  saturation or after two full rounds without improving the extraction
  cost; a gain resets that count. The two rounds allow a growing child
  to expose an improvement in an enclosing expression. Every round
  visits a finite snapshot, and a success strictly lowers a nonnegative
  cost, so the strategy terminates without counting work or nodes or
  consulting a hidden watchdog. A later search can improve again.
- **Portfolio**: run two fixed complementary orders of the local rules
  with small whole-expression beams, interleaving their steps. Each keeps
  the three cheapest distinct forms within 20% of the best cost; first
  seen breaks ties within each order. Stop a beam run when both frontiers
  are empty or after two layers without a lower cost. If the run improves
  the result, restart both beams from the winner. After a beam win, run the cheap passes again to
  close under both phases, until neither can improve the result or the
  budget stops the computation. There is no public tuning class.
- **Extraction lower bounds**: either search can stop before proposing
  more moves when its current result attains a certified minimum for the
  default operation count. The shortcut covers small scalar forms over
  unrestricted variables, including read-once sums and products, and scaled
  waves when the selected local Fu moves stay inside a one-variable wave
  polynomial. It does not apply
  to caller-supplied costs or infer variable independence from declared
  domains or general guards.
- **Candidate checking and reports**: use the existing independent checker
  (exact arithmetic and Euler identities first, sampling otherwise).
  Reuse evidence for the same pair across the phases. Only exact evidence
  may be reused in reverse, chained, or carried through identical scalar
  arithmetic contexts. The checker also reuses its exact proof of the
  square-of-a-sum schema: each instance must match every term and both
  operands must be finite scalars on their domains. The proof is separate
  from the code proposing expansions. This exact cache is separate from search classes,
  which can include sampled edges. Samples aren't promoted to proof. Speculative
  steps with changed explicit obstructions need an exact verdict. The report's existing steps identify
  competitors and their costs, including which portfolio order proposed
  them. Only the winning path exposes a result; rejected steps have no
  `after`. No new budget, result, or report type is introduced.
- **Determinism**: parts in argument order, methods in registry order,
  fixed tie-breaks, no iteration over handle-keyed tables, no threads. The
  same answer for any `threads`.

### Components batch: equal-result timing

Paired release Python runs against the landed search merge, one process
per side, cache off, nine alternating A/B pairs. Each repetition rotated
strategy order and took the median of 17 batches of 20 calls. All 27
inputs, including guarded double sine, agreed in all three strategies.
Median new/old ratios across inputs were 0.994× (passes), 0.997× (search),
and 0.991× (portfolio); the largest per-input medians were 1.015×,
1.015×, and 1.009×, within run-to-run variation. No portfolio order or
budget changed. Fixed-head method masks avoid visiting unrelated methods
in passes, and search skips an inert pair of bare powers when the only
move would reproduce their already combined power.

The piecewise/limits batch was measured with the same paired protocol.
All 27 results still agree in every strategy. Median ratios were 0.998×,
1.000×, and 1.000×; maximum per-case medians were 1.015×, 1.025×,
and 1.017× (within measurement variation). One shared output-head check
routes both exact component and piecewise checks; unrelated candidates
never enter the piecewise checker. Portfolio ordering is unchanged.

The radicals batch adds a power-base filter shared by the passes and the
searches: ordinary powers need not call rules for a tower, product, or
quadratic sum. The same 27 cases again agree; median ratios were 0.990×,
0.999×, and 0.996×, with worst observed per-case medians of 1.025×,
1.026×, and 1.015×, within variation across alternating runs.

The Kronecker batch kept the same rule ordering and the same 27 results.
Median new/old ratios were 0.995×, 0.999×, and 1.001×; maximum per-case
medians were 1.023×, 1.028× and 1.035×, within pair-to-pair variation.

### Final method packs: equal-result timing

The final comparison used the same source baseline for all three
strategies (`main` at `9831cab2`). In release Python with the operation
cache off, two persistent workers alternated measured batches per case.
All 27 cases agreed in each of 21 paired rounds, for each strategy.
Median new/old ratios were 0.994× (passes), 0.991× (search), and 0.995×
(portfolio). The largest per-case medians were 1.030×, 1.028×, and
1.026×; those cases varied across repeated runs. The paired runs did
not show a reproducible material slowdown. This is a timing measurement,
not a guarantee about any individual call.

The passes record which named heads they actually visit. Absent heads
therefore do not schedule unused Gamma, Bessel, Kronecker, component or
piecewise moves. Search also screens by the argument heads needed by
power and log moves before proposing them. The independent checker still
checks every candidate used by search. No portfolio orders or knobs
changed.

## Custom methods

`method_custom={name: method}` is per call. A method is an ordered iterable
of symbolic `Rule(pattern, becomes=...)` expressions or a function taking an expression and
returning a candidate expression (or `None`). C accepts the data form, as
an ordered list of rule expressions for each name. In Python the same
keywords can be bound once with `e.simplify.with_options(...)`.

Names are prefixed `custom.`; `method="custom"` selects all custom methods,
`method="custom.example"` selects that method and its named descendants, and
`method_exclude=` removes selected methods by the same names. Built-in and
custom names cannot collide. Names are tried in lexical order, rules within
one set in caller order. Custom methods run on parts after the built-in
strategy and are never admitted to an equality class. A sweep must not
raise the whole cost; an equal-cost custom rewrite may be kept but does not
start a new sweep. Callbacks are eager, not memoized or deferred. An
exception raised by a Python callback, also by a callable `cost=`, stops the
simplification and comes through unchanged; a Ctrl-C there raises
`Cancelled` as anywhere else.

A result that uses an unchecked custom method is conditional on its
correctness. The existing report names those assumptions and cannot return
proved evidence for that conditional result. `checked=True` instead requires
an independent exact check of each cost-admissible custom candidate. A
refutation or inability to prove one raises; sampling does not suffice.

## Certification

While recording, `simplify` records its own `rewrite_chain` certificate:
claim `equal(expression, result)`, a payload header holding the two sides
and their separate guard lists, then one entry per accepted step
(the rewritten part as function and arguments, its output, the side
conditions, and the indices of the theorems it cites). Replaying the steps
in order from the input (each part replaced by its output, parents rebuilt
by construction) gives the result.

| Level | How |
|---|---|
| `verin_proved` | Both sides read as the same rational function with the same domain: ordinary rational normalization and collecting, or the Euler-coordinate check below. A trig/exp rewrite-chain check also requires exact evidence for the recorded steps. |
| `numerically_checked` | Each step and the claim at sample points when the exact checks decline (for example, log steps). |
| `lean_certified` | Lean replays the cited rules, checks equality of domains, and checks equality of values there. In particular `log x` needs `x ≠ 0` and `tan x` needs `cos x ≠ 0`. |

### Exact Euler-coordinate check

The checker reads the original expression trees (or a step's raw call and
output), not the simplifier's normal form. With $E=\exp(iu)$, it reads
$\sin u=(E-E^{-1})/(2i)$ and $\cos u=(E+E^{-1})/2$; tangent is their
quotient, including the cosine obstruction. With $E=\exp(u)$ the even
and odd hyperbolic functions use the same sum and difference divided by
2, and hyperbolic tangent is their quotient. The arguments must be
Gaussian-rational affine forms in finite scalar symbols. A common
rational denominator $d$ puts the linear parts on one lattice: for each
symbol $z$ the two coordinates are $\exp(z/d)$ and $\exp(iz/d)$.
Thus $\exp(u+v)$ and $\exp(u)\exp(v)$ use the **same** monomial,
not three independently named atoms. Constant shifts use separate formal
units, specialized to $\exp(1/d)$ and $\exp(i/d)$ only in the soundness
argument. No independence is assumed for those constants.

The underlying independence theorem is the classical solution-space
theorem for linear ODEs with constant coefficients: the functions
$t^k e^{\lambda t}$, for distinct characteristic roots $\lambda$ and
$0 \le k < m_\lambda$ for the corresponding root multiplicity, are
linearly independent. Equivalently, apply
$\prod_{\mu\ne\lambda}(D-\mu)^{m_\mu}$ to isolate the $\lambda$ term;
on its polynomial coefficient each $D+\lambda-\mu$ is invertible
because it is triangular with nonzero diagonal. Restricting to generic
lines with distinct slopes for the finitely many distinct linear forms
proves independence of their exponentials over polynomial coefficients
in several symbols. This explains the Laurent representation; the
checker does **not** use the converse to refute a claim, since assumptions
or the constant specialization can introduce other identities.

Cross multiplication compares the values exactly over $\mathbb Q(i)$.
The checker tracks both final denominators and intermediate obstructions
(including explicitly unequal guards). In those obstructions it removes
only common monomials in the nonvanishing exponential coordinates, never
powers of ordinary symbols. It proves equal domains by mutual containment
of the zero sets, using exact polynomial divisibility as a sufficient
criterion. These identities on formal units remain valid after their
exponential specialization. Unsupported expressions (logarithms,
nonlinear exponents, non-integer powers other than the literal imaginary
unit, other branch-sensitive functions), unproved domain equality and
size-limit hits all fall through to the existing checks.

## Workloads

`test_issue_17141_slow` is runnable in `benchmarks/workloads/sympy-simplify.json`.
As in the original test, only `simplify` is measured, after the expression
has been rewritten to logarithms. The setup uses the explicit principal
branch for this one value rather than requiring a general inverse-trig
rewrite. To verify the expected value independently, let $z=1+i$,
$s=\sqrt{1-z^2}=\sqrt{1-2i}$ (principal root) and $w=s+iz=s-1+i$.
Then $w^{-1}=s-iz$, so
$\cos(\pi/2+i\log w)=(w-w^{-1})/(2i)=z$. Writing
$s=a-i/a$ gives $a=\sqrt{(1+\sqrt 5)/2}>1$, hence $w$ is in the
open first quadrant. Consequently $\operatorname{Re}(\pi/2+i\log w)$
is strictly between 0 and $\pi/2$, selecting the principal arccos
solution in the open strip $0<\operatorname{Re}(\arccos z)<\pi$.
Squaring this value gives $(\pi+2i\log w)^2/4$, the exponent of 2
in the expected result. The stored SymPy timeout and symrs comparison
are carried over from the blocked entry.

The remaining items in `benchmarks/blocked.json` are unchanged:
`test_sincos_rewrite_sqrt_257` is `rewrite(sqrt)` by Gauss periods (not
simplify); `stackoverflow:q79910194` is pure-Python polynomial arithmetic
(degree 131,072), not CAS work.

For circular identities, a total finite composite angle can be substituted
for a formal Euler coordinate. For example, the checker can prove the sine
double-angle identity at `x*y` by assigning one coordinate to that product
and reusing it in `2*x*y`. It does not make opaque coordinates out of
arguments with possible poles, nor use this substitution for derivative
or exponential checks.

### SymPy-source comparisons with Mathematica

`benchmarks/mathematica/simplify.json` transcribes scalar inputs and stored
answers from the pinned SymPy tests and from Verin’s public simplification
suite. Every row names its source; exact expected values are stored alongside
inputs, not generated during measurement. Specialized tests (for example
`sqrtdenest` or `trigsimp`) supply expressions and expected values, not
performance expectations for generic simplification. The existing closed
logarithmic-power benchmark supplies its input, answer and stored SymPy
timeout. The runner never imports SymPy or refreshes a reference.

```sh
cargo build --release --locked -p verin-benchmarks --example sweep
uv run just/mathematica_simplify.py --output target/simplify-comparison.json
```

Each case has two rows: the default Verin passes against `Simplify`, and
Verin `search` with all built-in families against `FullSimplify`. The
latter two use the fixture's same wall budget, with an explicit
`TimeConstraint` on `FullSimplify` and a separate outer watchdog. The
runner alternates which side goes first, compares warmed uncached calls,
and uses the shared Mathematica lock and load threshold. Raw per-round
samples and a Markdown gap list stay in `target/`; both are updated as
each pairing completes.

Equivalence to the stored answer is checked outside the timed region.
Regular complex inputs and selected poles are checked separately:
Mathematica sometimes removes a hole that Verin must retain. The report
distinguishes counterexamples, inconclusive checks and observed differences
in definedness. Finite probes do not prove that two domains coincide.
Comparable output values use Wolfram `LeafCount` as a common size measure
(guards are reported separately); larger results are ranked before positive
wall gaps. A smaller Mathematica value that fills a hole is a quality target
only on the original domain, not a reason to remove the guard. Unchecked
results, sampled domain differences, and larger Verin values are excluded
from the wall ranking.

### Scalar quality frontier

The fixed quality panel compares the default Verin simplifier with both
Mathematica `Simplify` and `FullSimplify` on the **same input and declared
symbol domains**. The 183 inputs come from stored SymPy test fixtures (78),
the captured real-source corpus (87), and textbook and Verin test expressions
(18) in `benchmarks/mathematica/simplify-textbook.json`. The panel excludes
special-function, matrix and calculus expressions. These are inputs to the
scalar simplifier, not timing proxies for the operations from which they were
collected.

```sh
cargo build --release --locked -p verin-benchmarks --example sweep
uv run just/simplify_frontier.py --revision "$(git rev-parse HEAD)" \
  --output target/simplify-frontier.json
```

Each operation is attempted with a five-second outer watchdog and a shorter
engine limit. Short serial batches share one Wolfram session under the
license lock and close it before the next admission wait. Kernel startup and the
correctness audit are outside the timed simplification. The runner writes
full expressions, conditions, timings, audits, and per-input comparisons
outside the tracked tree. The
size measure counts every occurrence of a head or atomic value in the held
expression. Rationals count as one atom, exponential spellings as one head,
and square-root spellings as the corresponding half power. Reciprocal syntax
and the code-form literal for the imaginary unit are normalized to the same
size as their alternate spellings. Only value size
is compared; retained conditions are reported, not counted as extra value
size. Verin's output is not pre-simplified by Mathematica to count its size.

**Direct Boolean domain-change witness outside the scored panel.** Exact
substitution into `Piecewise((7, x > 0 ∧ 1/y > 0), otherwise=3)` at
`x = −1, y = 0` returned undefined instead of `3`. Substitution now
rebuilds the test in order and never evaluates the unused reciprocal.
At `x = 1, y = 0` the reciprocal is reached, so the result stays undefined.
Substituting just `y = 0` retains precisely the portion that stops before
the pole. The rule also applies inside guarded tests: it preserves the
guard's restriction without forcing a skipped Boolean operand.

**Nested domain-change witness outside the scored panel.** For real `x,y`,
put `u = Piecewise((7, 1/y > 0), otherwise=8)` and
`v = Piecewise((u, x > 0), otherwise=3)`. At `x = −1, y = 0` the outer
otherwise branch should return `3` without asking the inner test. The
constructor instead splices the inner branches into the outer partition.
Exact substitution then encounters the pole inside the combined test and
returns undefined. At `x = 1, y = 0` the pole is reached and the result
should still be undefined. The constructor now leaves an inner partition
with partial tests nested, so substituting into the outer otherwise branch
does not touch the inner pole.

**Fixed domain-change witness outside the scored panel.** For real `x`,
`Piecewise((7, abs(1/x) >= 0), otherwise=3)` was constructed as the
unconditional value `7`. At `x = 0` the first test is undefined, so the
source selects neither branch. The sign fact holds only where `1/x` is
defined. `exp(1/x) > 0` exhibited the same defect. These are correctness
regressions, not additional size measurements. The fix checks definedness
before treating a fact as a constant test. It also requires total tests
before combining adjacent equal-valued branches, so a later `True` cannot
hide an earlier pole. The regression verifies that the result remains
undefined at zero whether the partial test is true or false when defined,
or both branches return the same value.

**Finite-set membership witness outside the scored panel.** Solving
`x = 2 ∧ x ∈ FiniteSet()` over the reals raised an error instead of
returning the empty set. The empty set is a valid membership operand,
not a declared symbol domain. Piecewise construction now checks
finite-set test definedness from the value and the set's members;
qualification falls back to that ordered decision when the set is not a
symbol domain. The regression verifies that `2` is excluded.

The audit separately checks exact symbolic equality and agreement at exact
substitutions (evaluated at up to 70 digits), including poles, negative and
complex values, and piecewise boundaries where applicable. It keeps the
source held until after substitution, checks ordered piecewise branches in
order, and checks a branch-local guard only if its branch is selected. Like
outer guards, local guards are retained for the domain audit but do not
add to value size. The report lists witnessed domain changes before any
size gaps. A sampled
agreement or lack of witnesses does not certify equality on the entire
domain. A raw leaf count is not a size verdict: a wrong answer, an
empty input domain, a timeout, an untranslated result, or unresolved
value or domain evidence has no per-input size verdict. A witnessed
Mathematica domain extension still has a comparison on the shared domain
when the value evidence supports it.
For a quality rerun, `--reuse-references` retains completed Wolfram
measurements from the same workload and cap. A changed auditor rechecks
those answers without timing them again. Verin is always timed again;
its old audit is reused only if both the auditor and the exact value and
conditions are unchanged. `--reaudit` checks saved results without timing
any engine. A reused reference timing is not a fresh paired wall-clock
sample.

**Initial panel, Verin `7aacebee` against Wolfram 15.0.0.** The baseline
has a Verin answer and a `Simplify` answer on all 183 inputs after retrying
interrupted measurements. No probe witnessed a Verin wrong value or
domain change. This is not a clean correctness result: two rows had
unresolved guards (`e0f000dd96130409c696d00b`, `44ba894fc31f34011cbf23c7`)
and two had unresolved point values (`6721b1480105e474a513ee5f`,
`c68b7dce7fc886044b2df5ed`). There were 175 symbolic value equalities
and four sampled-only agreements; separately, 93 Verin domains were
checked and 86 were only sampled. Mathematica `Simplify` and
`FullSimplify` each extended the domain in 40 rows and lost it in one.
Five initial `FullSimplify` attempts were interrupted. Bounded retries
recovered two answers and recorded four capped calls in total (4.501 to
4.690 s); those four have no completed reference answer. For instance,
`FullSimplify` fills an undefined test at `x = 0` in
`piecewise-zip-ordered`, and both fill the `x + y = 0` hole in
`rational-square`.

A targeted audit of the four unresolved rows kept the original answers and
clock samples. It resolved the flagged probes for `e0f000dd` and `c68b7dce`
(no Verin domain difference at those probes) and checked the empty domain
of the closed input `6721b148`. To see the latter exactly, put `r = √5`,
`a = √(5 + r)` and `b = √(5 − r)`. Both roots are positive, so `ab = 2r`.
The denominator is `1440(a + 2b)² − 36000 − 7200r`; substituting
`a² = 5 + r`, `b² = 5 − r` and `ab = 2r` makes it zero. Both references
return `ComplexInfinity`, so the automatic reference domain-loss flags
for this closed input are not genuine witnesses: the source has no
finite value to lose. The case is excluded from the size ranking for
both references.

The evaluator still left a guard undecided at a transcendental root on
`44ba894f`. An exact half-angle check resolves
that case: writing `t = tan(x/2)`, `c = (2 - √3)/3`, `d = (8 + 4√3)/9`,
the source denominator `2 + cos(x + π/3) + sin(x)` is
`(3/2) · (d + (t + c)²) / (1 + t²)`. Wherever `cos(x/2) ≠ 0`, `1 + t²`
is nonzero. The two source summands are therefore opposite reciprocals,
and the four guards on Verin's zero are exactly the source's definedness
conditions. These follow-up checks are separate from the initial counts.

The four initially sampled-only Verin values also have exact checks:

- `verin-haversine-double-angle`: the definition is `sin(z/2)²`, so taking
  `z = 2x` gives `sin(x)²` on all finite complex inputs.
- `8baa9dd6`: the two closed radical expressions have the same numerator
  and square-root denominator by distribution and
  `√(2(17 + √17)) = √2 · √(17 + √17)`. The inverse half power in the source
  and the reciprocal of the principal root in the answer have the same
  nonzero-denominator requirement.
- `92f3bcc4`: the answer groups the original terms by the unchanged
  inverse fourth powers. For each source pair, with `A = caseVar1 + caseVar2`
  or `caseVar1 + caseVar3` and `b = log(z)`,
  `(A + b)² - (A - b)² = 4Ab` and `exp(-4b) = z⁻⁴`. The cancellation holds
  for nonzero `A` and `z`; the answer still requires precisely the same
  argument and denominator exclusions as the source.
- `08f01f2c`: put `h = caseVar1 - caseVar2`, `v = caseVar0 · √h`, and
  `L = log(caseVar3 · exp(caseVar5 · h) / caseVar4)`. Both spellings retain
  the same exclusions: `h`, `caseVar0`, `caseVar3`, and `caseVar4` nonzero.
  The answer combines the two exponentials in the second term and puts
  both terms over a common denominator. In addition,
  `(v/2 + L/v)² - (v/2 - L/v)² = 2L` and
  `exp(-L) = caseVar4 · exp(-caseVar5 · h) / caseVar3`, so their
  difference vanishes on that domain without changing a logarithm branch.

| Family | Inputs | Larger / same / smaller vs Simplify | Larger / same / smaller vs FullSimplify |
|---|---:|---:|---:|
| All (distinct inputs) | 183 | 42 / 97 / 40 | 54 / 103 / 18 |
| Rational | 58 | 28 / 22 / 4 | 29 / 22 / 0 |
| Assumptions | 32 | 16 / 12 / 4 | 18 / 13 / 1 |
| Exponential and logarithmic | 45 | 16 / 22 / 6 | 19 / 22 / 1 |
| Radical | 67 | 16 / 21 / 26 | 26 / 22 / 12 |
| Trigonometric | 65 | 14 / 42 / 8 | 17 / 45 / 2 |
| Complex | 26 | 3 / 12 / 10 | 7 / 17 / 1 |
| Hyperbolic | 11 | 3 / 6 / 2 | 5 / 6 / 0 |
| Piecewise | 4 | 1 / 2 / 1 | 1 / 2 / 1 |
| Algebraic | 7 | 0 / 3 / 4 | 0 / 4 / 3 |

Family tags overlap. Counts omit inconclusive comparisons and include
known reference domain extensions only as size comparisons on the shared
domain. Even restricting to symbolic value agreement for both engines and
no witnessed domain difference, rational is the leading gap against
`Simplify` (16 larger, 7 same, 4 smaller). Within that family, start with
rational expressions in algebraically related atoms: treating a square
root as unrelated to its radicand can prevent exact cancellation. Preserve
all source poles when making that cancellation.

For speed, use only rows in which both engines have symbolic value
agreement and checked domain evidence, and Verin's answer is no larger.
On this subset, the recorded Verin call was faster in all 79 comparisons
with `Simplify` (55 equal-size) and all 64 with `FullSimplify` (51 equal-size).
Median recorded call times were 0.142 ms versus 6.605 ms and 0.175 ms
versus 37.771 ms, respectively. These are single-call measurements, not
repeated speed estimates, and they say nothing about rows with poorer
quality or unresolved correctness.

### First rational fix: zero residuals involving square roots

The exact rational checker now clears denominators and reduces the
numerator using `D r² = N` for each principal root `r = √(N/D)`.
`D` is nonzero wherever the original expression is defined; the proof
never chooses a different root. When the residual vanishes, the answer
is zero with the original division conditions, not an unguarded zero.

On the quadratic partial-fraction row `f0b264ac`, the value fell from
111 leaves to one. Both Wolfram references also return zero, but leave
it defined at source poles. Write `Δ = b² − 4ac`, `s = √(1/Δ)`, and
`r± = x + (b ± Δs)/(2a)`. Then `r+ r− = (ax² + bx + c)/a` and
`s(1/r− − 1/r+) = 1/(ax² + bx + c)`. The returned conditions keep
`a`, `Δ`, both `r±`, and the quadratic nonzero, exactly the source
restrictions. The first spot remeasurement was 0.217 ms versus the
baseline Verin call of 2.666 ms.

Remeasuring Verin on all 183 inputs changed only that one answer, with
no new wrong-value or domain-change witness. Unchanged answers reuse
exactly the same value-and-condition audits, and the changed answer is
checked by the identity above. Wolfram results and times are reused from
the baseline. The revised quality ranking is:

| Family | Larger / same / smaller vs Simplify | Larger / same / smaller vs FullSimplify |
|---|---:|---:|
| All (183 distinct inputs) | 41 / 98 / 40 | 53 / 104 / 18 |
| Rational | 27 / 23 / 4 | 28 / 23 / 0 |
| Assumptions | 15 / 13 / 4 | 17 / 14 / 1 |
| Radical | 15 / 22 / 26 | 25 / 23 / 12 |

Other families are unchanged. These are value-size counts, so they include
reference domain extensions only on the shared domain. The Verin rerun was
under shared machine load and does not give a revised speed ranking.

The largest remaining measured rational deficit with no *sampled* domain
witness was `a12a204` (96 vs 46 leaves). In fact the Wolfram result extends
its domain. Write `B = b²/c²`, `P = b⁴π²/(a²d²)`, and `s = √(B − P)`.
The source has the form `1/(1/a − 1/T)` with `T = a(1 − s − P/s)`.
On its domain, `T = a(s − B)/s`, so the value reduces to `a(1 − s/B)`.
At `a = c = d = 1`, `b = 1/π`, the source is undefined because `s = 0`,
whereas both Wolfram results are 1. A valid reduction can match the value
size only by retaining the source conditions separately. Reclassifying
this exact witness leaves 15 larger, seven equal, and four smaller
rational answers with symbolic agreement and no known domain difference
against `Simplify`. Rational remains the leading group to address.

### Second rational fix: nonzero quadratic quotients

Normalize both halves of a fraction in one principal square root, with
one common scale when clearing the radicand's denominator. Ordinary
polynomial cancellation proposes a smaller fraction. An independent
check verifies the cross product and checks that every new denominator
is nonzero under the source restrictions. Conjugation alone is not such
a proof: the other branch of the denominator can vanish at a point
where the source is defined.

The 183-input remeasurement changed only `a12a204`, from 96 to 49
leaves; the two Wolfram answers have 46 each. The independent audit found
40 equal values and ten points undefined on both sides, with no new
Verin correctness witness. For the exact domain check, use `B`, `s`, and
`T` as above and set `V = 1/a − 1/T`. The result keeps the six source
exclusions: `a`, `c`, `d`, `−a s`, `T`, and `V` must all be nonzero.
The new denominator `b²` is nonzero there because
`a T V = T − a = −a B/s`. The result therefore matches the input on its
whole domain and still excludes the extra point admitted by Wolfram.

The larger/equal/smaller counts did not change, but the rational group's
total excess among larger results dropped by 47 leaves against both
references. This is a quality gain, not a speed claim: the changed case
used about 4.67 million instructions versus 3.57 million before. The
largest remaining known same-domain rational deficit is `e0d09c3`
(30 leaves); it involves a rational function of a circular phase and
its double.

### Third rational fix: shared circular harmonics

When a rational expression already uses a circular phase and its double,
expand the doubled sine for a bounded normalization in the sine and cosine
of the shorter phase. The common denominator can expose squares that were
not adjacent in the source. Recombine paired reciprocal factors into a
reciprocal of the doubled sine. The independent Euler checker compares both
the exact value and the pole sets; it also requires both sides to evaluate
the same partial phase expressions. Conditions are retained unless the
proof shows that the proposed value itself excludes those points.

The 183-input rerun changed only `e0d09c3`: from 52 to 18 leaves, versus
22 for both Wolfram references. The independent audit found nine equal
values and three points undefined on both sides, with no new correctness
witness. The value equality and the full domain follow exactly: let
`t = tanh(x)`, `u = πt/2`, `S = sin(u)`, and `C = cos(u)`. The source
requires `t` to be defined and `sin(2u)` and `S` to be nonzero.
`sin(2u) = 2SC` makes the separate restriction on `S` redundant. On this
domain, multiplying the source's bracket `sin(2u)/S² + 4 S²/sin(2u)`
by `sin(2u)` gives `4(C² + S²) = 4`. Multiplying by the unchanged
coefficient `(π/4)(1 − t²)` gives the returned `π(1 − t²)/sin(2u)`;
its denominator retains exactly the required poles.

| Family | Larger / same / smaller vs Simplify | Larger / same / smaller vs FullSimplify |
|---|---:|---:|
| All (183 distinct inputs) | 40 / 98 / 41 | 52 / 104 / 19 |
| Rational | 26 / 23 / 5 | 27 / 23 / 1 |
| Trigonometric | 13 / 42 / 9 | 16 / 45 / 3 |
| Hyperbolic | 2 / 6 / 3 | 4 / 6 / 1 |

Other families are unchanged. Reference answers and times are reused.
The rational excess against `Simplify` fell from 302 to 272 leaves.
The changed row used 3.55 million instructions versus 1.71 million before;
this rerun is a quality comparison, not a new speed ranking.

### Fourth rational fix: separate a shared denominator

When different numerator terms cancel different factors of a common
product denominator, try splitting only those factors across the sum.
Every split factor must still occur in a denominator. Group terms having
the same remaining denominator before building the result, and verify
exact equality and pole preservation. Splitting without grouping was a
measured regression on `b8234d17` (63 to 76 leaves), even though it reduced
Verin's internal cost.

The grouped rerun measured all 183 inputs again and changed two answers.
Neither changed their larger/equal/smaller classification. The rational
excess against `Simplify` fell from 272 to 256 leaves.

- `b8234d17`: 63 to 49 leaves, versus 38 for `Simplify` and 20 for
  `FullSimplify`. The independent closed-value audit agreed. Let
  `z = (1 + i)/√2` and `w = (1 − i)/√2`. Using `zw = 1`, `z² = i`,
  and `w² = −i`, the four algebraic divisors in the source reduce to
  `−4w`, `−4z`, `4z`, and `4w`. Thus the source is
  `(π/2) (z/tan(πz) + w/tan(πw))`. Both phases are nonreal, so neither
  tangent has a zero or a pole there. The new answer has this form after
  multiplying the closed coefficients and using tangent oddness.
- `cf56bbbd`: 49 to 47 leaves, versus 45 and 44. The audit found 23
  equal values and 19 jointly undefined points. Let `a`, `b`, `c`
  denote `caseVar0`, `caseVar1`, `caseVar2`, and let `d` be
  `caseVar3 − caseVar4`. The original denominator is `abcd`; the new
  expression is a sum with denominators `c` and `ad`, divided by `b`.
  Wherever those factors are nonzero, multiplication by `abcd` gives
  the original numerator. Both spellings exclude precisely the same
  points under the stated assumptions.

No new wrong-value or domain-change witness appeared. Wall times were
remeasured under shared load, not used for a revised speed ranking.

### Fifth rational fix: normalize a coupled exponent

A small product in a power's exponent can cancel with a reciprocal
inside an additive factor. Try the existing rational cancellation only
on this bounded shape, including when the power is itself a factor.
Check the exponent and its domain exactly before rebuilding the power.
This does not require any principal-power law.

The 183-input rerun produced one changed answer, after a capped retry
completed the one interrupted call. `d6ae8b13` shrank from 33 to 19 leaves (18 for both Mathematica
results). With the corpus names abbreviated to `a`, `b`, and `c`, the
exponent `−c(1−(a+c)/c)` is exactly `a` because `c > 0`. The positive base
`b` allows its powers to combine, leaving `a·π·b^a/(c·sin(a·π/c))`. The
unchanged sine denominator retains its poles. The independent audit found
17 agreeing values, seven jointly undefined points, and no unresolved
points. Without the positivity assumption on `c`, cancellation retains
`c ≠ 0` as a condition inside the power.

No new wrong-value or domain-change witness appeared. `c68b7dce` first
hit the five-second cap, then completed in 3.171 s with the same value
and condition as before. The unchanged result can use the targeted
audit above: 12 agreeing values and five jointly undefined points. Its
value and poles can also be checked term by term. With `s = √5` and
`u± = √(2(5±s))`, both spellings retain the two denominators `1+x²`,
`1+x¹⁰`, the four `1+(4x±u)²/d²` (with `(u,d)` equal to
`(u+,s−1)` or `(u−,s+1)`), and the four `1+x²±ux/2`. The regrouping
moves only closed coefficients and uses
`√2·√(5+s) = √(2(5+s))` with positive factors. The additional displayed
condition `s−1 ≠ 0` is always true. The reference value `0` still
extends the domain (for example at `x = −i`), so its 396-leaf advantage
is not a domain-preserving rewrite.

The residual really is zero where defined. For each `t ∈ {−1,1}`, let
`u² = 2(5+t·s)`, `d = s−t`, `y = x²`, and `R = 1+y`. Since `d²+u²=16`,
`1+(4x±u)²/d²` is `16/d²` times `R±ux/2`. Also `√((5+t·s)/8)=u/4`,
using the positive roots. Thus the two source fractions with a given
sign and the same denominator combine to `(4±ux)/(20(R±ux/2))`.
Summing both signs gives `(2−aₜy)/(5Sₜ)`, where `aₜ=(1+t·s)/2` and
`Sₜ=R²−u²y/4=y²−aₜy+1`. Now `P=R·S₊·S₋=1+y⁵`. Adding the
`1/(5R)` term, the logarithmic derivative of this product gives
`1−yP′/(5P)=1/P`: each `2−aₜy` is `2Sₜ−ySₜ′`, and `1=R−yR′`.
This cancels the remaining `−1/P` exactly. All the steps apply only
where the listed denominators are nonzero.

Using only the original audit coverage, the rankings remain
40 / 98 / 41 and 52 / 104 / 19 against `Simplify` and `FullSimplify`.
On that same set, the rational excess against `Simplify` fell from
256 to 242 leaves. Adding the earlier targeted audits for unchanged
answers and the exact half-angle proof for `44ba894f` gives
41 / 100 / 41 and 53 / 106 / 19; the only new larger classification is
`c68b7dce` on the shared domain. These are quality counts, not a new
paired speed measurement.

The largest remaining gap without a reference domain discrepancy is
`3e4f8c5f`: 83 versus 22 leaves. Write its phase as `θ=2πi(b−a)/n`,
with `a,b,n` integers. At `n=0` the first condition is undefined: the
otherwise branch must not be selected. At `n≠0`, a true test `exp(θ)=1`
selects `n/n=1`. A false test makes the other branch's divisor
`1−exp(θ)` nonzero, while `exp(nθ)=1` since `b−a` is an integer. That
branch has value zero. So the reference piecewise result keeps the
source domain. Shortening the integer phase and applying strict scalar
arithmetic inside an ordered branch need separate proofs: a cancellation
inside one branch does not justify requiring its poles in another.

The next large same-domain radical gap, `6d50afc5`, has a real Laurent
polynomial under its square root. Multiplying the radicand by `x²y²z²`
gives `(x²+y²+z²)²`; the source excludes `xyz=0`. Taking the principal
root gives `(x²+y²+z²)/|xyz|`, because the numerator is nonnegative on
all three real domains. Cancelling or splitting this square must not
assume the variables individually positive or fill their poles.

### Closed algebraic zero proofs

A small, closed residual that mixes radicals with rational angles, or
contains a root of an algebraic radicand, can vanish without exposing a
simpler spelling of any individual constant. Keep these calls symbolic
unless the residual is proved to vanish. Ordinary symbolic sums do not
enter algebraic elimination. The reader bounds the size of the input,
constant coefficients, and the dimension of the exact quotient. It
admits only total arithmetic on the supported constants, not a division
by a possibly zero algebraic expression.

For `θ = mπ/n`, cosine satisfies `T_n(cos θ) = (−1)^m`, using the
Chebyshev recurrence; sine uses the complementary angle. For tangent,
`Im[(1 + it)^n] = 0` when `t = tan θ` is defined. The finite roots
partition by the reduced denominator of `k/n`; dividing out the
proper-denominator factors shrinks the relation without selecting a
conjugate by approximation. A reduced denominator of two is a tangent
pole and is not admitted. A principal power `r = b^(p/q)` with positive
rational exponent satisfies `r^q = b^p`, whether or not `b` itself
contains radicals.

In the common rational quotient, exact linear dependence gives
`P(e) = 0` for the residual `e`. If `P = X^k Q` with `k > 0`, the checker
evaluates `Q` on an outward-rounded enclosure of `e`. Only when the
cofactor is excluded from zero does it conclude `e = 0`. A small
residual alone is not evidence of equality, and a relation alone would
allow the wrong tangent conjugate or root branch. The result's
`rewrite_chain` certificate rechecks this exact decision from its two
sides. No new public operation or special-angle table entry is needed.

These three diagnostic inputs are separate from the fixed 183-input
panel. Before the change, Verin retained all three residuals. The new
release tests return `0` with proof replay on all three. Wolfram 15.0
returns `0` for the two trigonometric identities with either mode, and
for the nested cube-root residual only with `FullSimplify`:

| Residual | Verin before | Verin after | Simplify | FullSimplify |
|---|---:|---:|---:|---:|
| Cosine at `π/5` minus its radical value | 14 / 0.139 | 1 / 0.388 | 1 / 28.337 | 1 / 4.365 |
| Tangent at `π/12` minus its radical value | 9 / 0.042 | 1 / 0.180 | 1 / 0.041 | 1 / 0.080 |
| Cube root of `7+5√2` minus `1+√2` | 16 / 0.125 | 1 / 0.194 | 16 / 147.650 | 1 / 20.285 |

Entries are leaves / observed milliseconds, with one capped call per
result. The separate release rerun confirmed exact value and domain
agreement on all three closed inputs. The companion exact test checks
that a nonzero conjugate is not accepted as zero.

The release rerun after merging `fb0603d2` completed all 183 Verin calls
within the five-second cap. All values and condition lists matched the
preceding panel exactly, so its value and domain audits still apply. No
new correctness witness appeared. The rankings remain 41 / 100 / 41
against `Simplify` and 53 / 106 / 19 against `FullSimplify`. The rerun
used shared CPU slots and is not a new speed comparison.

A separate evidence replay covered the 88 inputs where the reference audit
had only sampled the domain or had not symbolically settled the value.
Using the original declarations and a cap of five seconds per input,
Verin's `simplify.report(minimum_evidence="proved")` returned the same
code-form result, including its conditions, with exact evidence for 64 of
those inputs. The other 24 did not reach the requested evidence level:
22 have a symbolic value match but only sampled domain evidence, and two
still have only sampled value agreement. This does not change the size
ranking or prove the reference results' domains; it supplies additional
exact evidence about Verin's results only.

For the two rows still classified as sampled-value after machine replay,
the earlier exact checks of the Verin forms also extend to Wolfram's
`Simplify` results. In `08f01f2c`, the squared numerators over `8v²` are
just `(v/2 ± L/v)²/2` in the notation above. Both results give zero on
the same domain. `FullSimplify` timed out.

The other row, `8baa9dd6`, is closed. Put `s = √17`,
`A = √(34−2s)`, `B = √(34+2s)`, and `C = √(2(34+6s+(s−1)A−8B))`.
The source and Verin both give `(s−1+A+C)/√(2K)`, where
`K = 4(17−s) + 8B + 2(1−s)A − AC + (1−s)C`. The exact rational
bounds `4.12 < s < 4.13`, `5 < A < 5.1`, and `6.49 < B < 6.51`
follow by squaring. They imply `0 < C < 7` and `K > 13`, so principal
roots and reciprocal powers here have no sign or domain ambiguity.
Wolfram's `Simplify` replaces `AC` in `K` by twice a square root.
Its radicand is `(17−s)(34+6s+(s−1)A−8B) = (AC/2)²` after expanding
and using `s² = 17`. Thus all three completed forms agree exactly;
`FullSimplify` timed out.

Some rows with symbolic value agreement but only sampled domain evidence
also admit direct domain checks:

- `99aafe73` cancels by distribution. Its declared functions are total
  complex-valued functions; the only source exclusion is `caseVar0 = 0`,
  which Verin's zero retains.
- `877927ca` uses `sin²(z)+cos²(z)=1` for the complex-valued function
  argument `z`. The two radicands become `2+2 cos(z)` and `2` without
  extracting any signed root, so their principal roots cancel the other
  two terms with no exclusions.
- `b08feb63` combines positive roots of `caseVar1`, `caseVar2`, and
  `caseVar0+caseVar1`. Each is strictly positive by declaration, as is
  `caseVar1√caseVar0 + caseVar0^(3/2)`. The argument of `arctan` is
  unchanged everywhere, including wherever that call is undefined.
- `a3c20119`: with `x = caseVar0`, the source excludes `0` and `±1`.
  The two coefficients of `log(1±1/x)` cancel pairwise. The last two
  terms sum to `log(1/x)/(x²−1)`, cancelling the coefficient in the
  cubic-denominator term. Verin preserves `0` through its reciprocals
  and `±1` through guards, without moving a complex logarithm branch.
- `piecewise-zip-under-product`: both tests partition the real line at
  `x=1`. All three answers give `2(x+3)` above the boundary and `10`
  at or below it. None has an undefined branch.
- `shared-denominator`: on `z+t ≠ 0`, the terms containing `x` sum to
  `−x+(z+t)x/(z+t)=0`. The denominator remains in all three results, so
  even a simultaneous zero of the numerator does not fill the exclusion.
- `log-positive-scaling`: multiplication by positive `2` preserves the
  principal argument, including on the negative real axis. Thus
  `log(2x)−log(2)=log(x)` for all nonzero complex `x`, the common domain.
  In `log-pythagoras` the complex Pythagorean identity makes the source
  log argument the nonzero constant `2` everywhere.
- `closed-log-power`: for `z=1+i` and the principal `s=√(1−z²)`,
  `(s+iz)(s−iz)=1`, so the logarithm in the source exists. The principal
  identity `arccos(z)=π/2+i log(s+iz)` applies off the real inverse-cosine
  cuts. Its square is the source exponent; the positive base `2` adds
  no exclusions.
- `cosecant-minus-cotangent`, `cancel-function`, `cancel-affine-function`,
  and `deep-absolute-cancel` preserve, respectively, the nonzero
  conditions on `sin(x)`, `f(x)`, `2x+3f(y)`, and `x−1`. In each case
  elementary algebra gives the reported Verin value on that domain, but
  the unguarded Wolfram result also admits points where the divisor is zero.
- The four `nested-*-euler-*` rows use the entire circular and hyperbolic
  exponential identities before applying the declared total complex
  function `f`. No division, branch choice, or excluded point is involved.
- In `d6ae8b13`, writing `x=caseVar0`, `p=caseVar1`, `q=caseVar2`, the
  exponents on the positive base `p` add to `−1+q−q(1−(x+q)/q)+1−q=x`.
  Only the sine zeros are excluded; `q>0` by declaration. Wolfram's
  cosecant is the same reciprocal and has the same poles.
- `b3a52b9c` just groups the two terms over `x=caseVar0` and writes the
  trigonometric quotients as tangent or cotangent. Their poles are the
  same in all forms. For real nonzero `x`, the principal `log(−x²)` has
  imaginary part `π`, so its reciprocal adds no exclusion beyond `x=0`.
- In `radical-angle-rational`, put `A=x²−1`, `B=y²−1`, `D=A−B`, and
  `R=√(−AB)`. Both source roots are exactly `R` (their radicands agree),
  and the source requires `aDAB ≠ 0`. The source's second and third
  terms combine by `sin²(z)+cos²(z)=1` to
  `(xR²/a²)[−2x²/D³+(x²/A+1)/D²]`. Its fourth and sixth terms combine
  to `(xR²/a²)[−2y²/D³−y²/(BD²)]`; the first and fifth together give
  `(xR²/a²)[4y²/D³+1/D²]`. Their sum is
  `(xR²/a²)(x²/A−y²/B)/D²=x/(a²D)`. The final pair contributes the
  same amount using `R²=−AB`. Verin's guards retain `AB≠0`; the
  reference results omit that restriction.

### Normalize positive scales in principal square roots

The exact rational residual checker now factors out positive rational
content before assigning coordinates to principal square roots. For
`c>0`, `√(c z)=√c·√z`, including on the complex cut: positive scaling
preserves the principal argument. Coordinates of roots in nested
radicands are normalized first. Only the value proof uses the new
coordinates; the returned zero keeps the original inversion conditions.

The rerun changed `c68b7dce` from 397 value leaves to one, a guarded zero.
The zero identity was proved above. The new condition list retains
`1+x²`, `1+x¹⁰`, and both sets of four quadratic denominators, along with
the always-nonzero `√5±1`. The two spellings of each sign's quadratic
have the same zeros by the positive-scaling calculation above. In fact,
the product identity `P=(1+y)S₊S₋=1+y⁵`, with `y=x²`, shows that all the
retained exclusions are exactly the roots of `1+x¹⁰`. The reference zero
has no such exclusion. The measured value size ties both references; the
outputs do not have the same domain. The independent audit found 12
agreeing points and five jointly undefined points, with none unresolved.

| Family | Larger / same / smaller vs Simplify | Larger / same / smaller vs FullSimplify |
|---|---:|---:|
| All (183 distinct inputs) | 40 / 101 / 41 | 52 / 107 / 19 |
| Rational | 26 / 26 / 5 | 27 / 26 / 1 |

All 183 Verin calls completed. `c68b7dce` was the only changed answer;
the other audits and the reference timings were reused. There were no
wrong-value or domain-change witnesses in the panel. The previously
reported piecewise construction defect is outside the panel. Excluding
reference domain extensions, 18 rational answers remain larger than
`Simplify`, with a total positive excess of 160 leaves. The largest
same-domain gap remains the ordered integer-phase piecewise input
`3e4f8c5f` (83 versus 22 leaves).

The changed call took 164.900 ms, down from 2482.580 ms in the previous
rerun, versus 83.000 ms for `Simplify` and 74.981 ms for `FullSimplify`.
These are single-call measurements under different machine loads, not a
new paired speed ranking.

Some of the remaining leaf excess is representational. For example,
`two-angle-cotangent-product` has the same two quotients and poles as
Wolfram's `Cot[x] Cot[x+y]`, but uses ten more leaves: Verin's existing
`cot` spelling constructs `cos(u)/sin(u)` and does not keep a cotangent
node. This is still counted as larger. `1/tan(u)` is not an interchangeable
shortening: it is undefined where `cos(u)=0` and `sin(u)≠0`, where the
cotangent is zero. A compact reciprocal-function notation that round-trips
through the existing names is a possible output improvement, not a reason
to remove these gaps from the ranking.

The closed comparison `b8234d17` (49 / 38 / 20 leaves for Verin,
`Simplify`, and `FullSimplify`) also needs more than reciprocal notation.
With `w = (1+i)/√2` and `z = πw`, the four algebraic divisors in the
source, in order, are `4iw`, `−4w`, `4w`, and `4 conjugate(w)`. This
follows from `w²=i` and `conjugate(w)=−iw`. Grouping the two angles gives
`π/(2w) · (i/tan(z) + 1/tan(−iz))`. Since `tan(−iz)=−i tanh(z)` and
`i/w=w`, this is `(z/2)(cot(z)+coth(z))`, the two reference forms.
Both original angles are nonreal: neither their sines nor their cosines
vanish. Thus the rotation and the reciprocal spellings preserve the
domain of this closed value. In general, replacing an inverse tangent by
cotangent still needs proof that its cosine is nonzero.

Two smaller assumption-dependent gaps, `a6b764cf` and `edaceb49`,
combine principal powers of three strictly negative bases. For negative
real `u`, its principal power is `u^s = |u|^s exp(iπs)`. If `q` is the
product of the three bases, their combined magnitude power is `(-q)^s`
and the phase is `exp(3iπs)`. At `s=n/3` this phase is `(-1)^n` for
integer `n`. At `s=1+3/n`, the phase is `−exp(9iπ/n)`; the minus sign
and the factor `−q` from the magnitude power give `q`. This is valid
only for `n≠0` in the second case, as in the original exponent. A rule
that merely multiplies the negative bases and keeps the shared exponent
would in general select the wrong principal value.

### Exact checks for the five sampled value agreements

The rerun records five sampled value agreements. The following checks
establish equality for the saved values on their full source domains;
they do not reclassify the original automated audit or change the size
ranking.

- `verin-haversine-double-angle`: the haversine is
  `(1 − cos(θ))/2 = sin²(θ/2)` for all complex `θ`. Neither side has a
  pole or a branch choice. Set `θ = 2x`.
- `e0d09c3`: the [circular-harmonic proof](#third-rational-fix-shared-circular-harmonics)
  gives both the value identity and the pole equivalence for the saved
  quotient, including the requirement that the original phase be defined.
- `8baa9dd6`: put `s = √17`, `r = √2`, `a = √(17−s)`,
  `b = √(2(17+s))`, `k = √34−r`, and `c = √(34+6s+k·a−8b)`.
  The source and the result both have numerator `(s−1+r(a+c))/16`
  and denominator the principal square root of
  `D = (17−s)/32 + b/16 − (k+c)a/64 − kc/128`.
  In forming `b`, the two positive roots can be multiplied without a
  branch change. The rational bounds `4 < s < 4.2`, `3.5 < a < 3.7`,
  `6.4 < b < 6.6`, and `4.4 < k < 4.5` give `4.5 < c < 5` and
  `D > 3/40`. Thus both closed quotients are defined and equal.
- `92f3bcc4` and `15927cf6`: write `t` for a sum in an exponent
  denominator and `L = log(x)` for the corresponding logarithm. The
  exponents `−(t+L)²/t` and `−(t−L)²/t` differ by `−4L`, and
  `exp(−4L) = x⁻⁴` wherever the original logarithm is defined. Each
  pair cancels exactly there, without rewriting the principal logarithm.
  For `92f3bcc4`, Verin groups summands with the same reciprocal fourth
  power; the two original sums `t` and both logarithm arguments must
  remain nonzero. For `15927cf6`, there is just one sum `t` and two
  logarithm arguments, all of which must remain nonzero. Both completed
  references for `15927cf6` use reciprocal exponentials; these introduce
  no further exclusions since a finite exponential is never zero.
  An unconditional zero would lose the original restrictions.
- `08f01f2c`: put `t = x₁−x₂`, `h = x₀·√t`,
  `E = exp(x₅t)`, and `L = log(x₃E/x₄)`, using the corpus's symbol
  indices. With `A = exp(−(h/2+L/h)²/2)` and
  `B = exp(−(h/2−L/h)²/2)`, the source is
  `√2·(A − x₄ E⁻¹ B/x₃)/(2√π·h)`. The result brings the factor
  `x₃` into the common denominator and uses the entire identity
  `E⁻¹ B = exp(−x₅t−(h/2−L/h)²/2)`. Both keep the same principal
  square root and logarithm; `t⁻¹ᐟ²` equals `1/√t` for `t ≠ 0`
  using that same principal value. Both require `x₀`, `t`, `x₃`, and
  `x₄` to be nonzero and the same logarithm to be defined. No
  exponential becomes a divisor with a zero.

### Recheck after preserving partial piecewise tests

The 183-input rerun after the piecewise construction fix above returned
identical Verin values and condition lists. One Verin call hit the
five-second watchdog during the initial sweep; a separate capped retry
completed in 0.064 ms with the same value and conditions as before.
The reference results and earlier independent audits therefore still
apply. The size counts are unchanged: 40 larger, 101 equal, and 41
smaller against `Simplify`; 52 larger, 107 equal, and 19 smaller against
`FullSimplify`. There were no wrong-value or domain-change witnesses in
the scored panel. The remaining size ranking is unchanged, headed by the
same-domain ordered phase example `3e4f8c5f`.

The follow-up that keeps nested partitions with partial tests on their
own branch also completed all 183 calls. Every result and condition list
was identical to the previous run, so the same size counts and audit
classifications apply. The nested-test regression checks both sides of
selection at the pole: the outer otherwise value is `3`, and selecting
the inner test remains undefined. This fix does not yet change direct
Boolean substitution or shorten the ordered phase example.

The subsequent ordered Boolean substitution fix completed all 183 Verin
calls, with the same values and conditions as the previous run. The
longest call was 176.597 ms under shared load; this is not a new comparative
speed measurement. With frozen Mathematica results and audits, the size
counts and largest same-domain gap remain unchanged. The fix addresses the
off-panel witness above, where exact substitution had reached an inactive
reciprocal.

**Remaining leaf excess after ordered substitution.** The size columns
count larger / same / smaller, including comparisons on the shared domain
when the reference fills a hole. The excess columns sum the extra Verin
leaves in larger comparisons without a witnessed domain difference. They
exclude reference domain changes and do not subtract Verin's wins on other
inputs. Families overlap and are ranked by excess against `Simplify`.

| Family | Inputs | Size vs Simplify | Size vs FullSimplify | Excess vs Simplify | Excess vs FullSimplify |
|---|---:|---:|---:|---:|---:|
| Rational | 58 | 26 / 26 / 5 | 27 / 26 / 1 | 160 | 252 |
| Assumptions | 32 | 15 / 13 / 4 | 17 / 14 / 1 | 138 | 148 |
| Exponential and logarithmic | 45 | 16 / 23 / 6 | 19 / 23 / 1 | 109 | 132 |
| Radical | 67 | 15 / 25 / 26 | 25 / 26 / 12 | 93 | 290 |
| Complex | 26 | 3 / 13 / 10 | 7 / 18 / 1 | 75 | 154 |
| Piecewise | 4 | 1 / 2 / 1 | 1 / 2 / 1 | 61 | 61 |
| Trigonometric | 65 | 13 / 43 / 9 | 16 / 46 / 3 | 43 | 72 |
| Hyperbolic | 11 | 2 / 6 / 3 | 4 / 6 / 1 | 7 | 23 |
| Algebraic | 7 | 0 / 3 / 4 | 0 / 4 / 3 | 0 | 0 |

The independent ordered-test re-audit completed for `piecewise-zip-ordered`,
`piecewise-zip-under-product`, and `3e4f8c5f`. It again found that both
Mathematica results fill the pole of `piecewise-zip-ordered`; it did not
find a Verin domain change on any of the three inputs. The fresh re-audit
of `absolute-by-cases` did not complete because the Wolfram kernel was
suspended or timed out. The saved answers for that input have a direct
exact check: all three select `x` for real `x ≥ 0` and `−x` for real
`x < 0`, with neither branch introducing any restriction.

The qualification follow-up (`d2201ab4`) also completed all 183 Verin
calls under the five-second cap (longest: 639.901 ms under shared load).
No value or condition list changed, so the existing value and domain
audits, leaf counts, and family order still apply. The off-panel empty
membership witness is covered by its exact solve regression. The
in-panel `power-shift` still uses seven leaves against three for both
references.

### Positive rational power offsets

The 183-input rerun at `ee7ebf4d` changed only `power-shift`, from
`2^(x−2)·4` to `2^x` (seven leaves to three, tying both references).
For a positive rational base `b`, principal powers use the real
`log(b)`. Thus `b^(z+k) = b^k·b^z` for finite complex `z` and an integer
`k`. The checked rewrite matches `b^(−k)` as an exact rational
coefficient, bounds the shift, and does not modify the domain of `z`.
The independent audit found symbolic equality and agreement at all 12
trial points. The same identity proves equality on the entire source
domain, including for complex `x`.

| Family | Larger / same / smaller vs Simplify | Larger / same / smaller vs FullSimplify | Excess vs Simplify | Excess vs FullSimplify |
|---|---:|---:|---:|---:|
| All (183 distinct inputs) | 39 / 102 / 41 | 51 / 108 / 19 | 209 | 426 |
| Rational (58 inputs) | 25 / 27 / 5 | 26 / 27 / 1 | 156 | 248 |

The excess columns exclude witnessed reference domain extensions; all
other family counts are unchanged. No Verin wrong-value or domain-change
witness appeared. All Verin calls completed (longest 158.775 ms). The
changed answer took 0.092 ms against the saved 33.867 and 117.305 ms;
this is a quality rerun, not a new paired speed comparison. The leading
same-domain gaps are ordered integer phase (`3e4f8c5f`, 83 vs 22 leaves),
a principal Laurent square root (`6d50afc5`, 53 vs 20), and the closed
complex angle quotient (`b8234d17`, 49 vs 38).

A fresh 183-input run at `9c4d83a0` after merging main returned the same
values and conditions on every input. All calls completed (longest
157.468 ms), so the saved reference and correctness audits still apply
and the rankings are unchanged.

### Ordered integer phases: preserve the original proof input

A bounded rational check can reduce an exponential to `1` when its phase
is an integer multiple of `2πi` after exact division. The simplifier now
tries that proof before rewriting the phase's children. It preserves the
original poles, including poles restricted to one piecewise branch.

The 183-input rerun at `e5ac8547` changed no values or condition lists.
No calls timed out, and the existing audits found no wrong-value or
domain-change witness. The leading remaining input, `3e4f8c5f`, stayed
at 83 leaves versus 22: its otherwise value can contract to a guarded
zero in isolation, but branchwise verification still declines after the
remaining denominator is rewritten. The focused regression exercises
an independent selector and checks that the pole stays restricted to
the exponential branch.

Checking exact congruence of the exponential phases in the remaining
pole condition then allowed the otherwise branch to contract. The real
workload's selector is `exp(θ) = 1`, with `θ = 2πi(b−a)/n` and all three
symbols integral. At `n = 0` the selector is undefined, and the simplified
result retains that exclusion. At `n ≠ 0`, the true branch divides `n`
by `n`. The otherwise branch is reached only when `exp(θ) ≠ 1`; its
quotient is zero because `exp(nθ) = 1`. The result retains the nonzero
denominator condition on that branch only. The shorter spelling of the
phase in this condition is the same rational function with the same
pole, so it does not change the selected branch's domain.

**No Verin wrong-value or domain-change witness.** The 183-input rerun
at `e6fe49fc` changed only `3e4f8c5f`, from 83 to 27 leaves against 22
for both references. The independent audit agreed at all 14 defined
points and all three poles. The argument above covers the entire domain.
All calls completed (longest 237.002 ms). The changed call took 0.737 ms;
these shared-load times are not a paired speed comparison.

| Family | Larger / same / smaller vs Simplify | Larger / same / smaller vs FullSimplify | Excess vs Simplify | Excess vs FullSimplify |
|---|---:|---:|---:|---:|
| All (183 distinct inputs) | 39 / 102 / 41 | 51 / 108 / 19 | 153 | 370 |
| Rational | 25 / 27 / 5 | 26 / 27 / 1 | 100 | 192 |
| Radical | 15 / 25 / 26 | 25 / 26 / 12 | 93 | 290 |
| Assumptions | 15 / 13 / 4 | 17 / 14 / 1 | 82 | 92 |
| Exponential and logarithmic | 16 / 23 / 6 | 19 / 23 / 1 | 53 | 76 |
| Trigonometric | 13 / 43 / 9 | 16 / 46 / 3 | 43 | 72 |
| Complex | 3 / 13 / 10 | 7 / 18 / 1 | 19 | 98 |
| Hyperbolic | 2 / 6 / 3 | 4 / 6 / 1 | 7 | 23 |
| Piecewise | 1 / 2 / 1 | 1 / 2 / 1 | 5 | 5 |
| Algebraic | 0 / 3 / 4 | 0 / 4 / 3 | 0 | 0 |

Excess excludes witnessed reference domain extensions. The five residual
leaves on `3e4f8c5f` are in the unchanged selector. The largest remaining
same-domain gap is the principal Laurent square root (`6d50afc5`,
53 vs 20 leaves against `Simplify`).


The rerun on merged main `d4db6661` returned identical values and conditions
on all 183 inputs (longest 655.917708 ms); all audits and the ranking above
are unchanged.

### Principal roots of real Laurent squares

For small real Laurent polynomials, factor the radicand and recognize an
exact rational square, then propose the magnitude of its square root.
The scan bounds the symbols, integer exponents and expanded term count.
A single inverse of order at most two stays on the lightweight
square paths rather than entering Laurent factorization.
Factoring only proposes a value: the independent checker proves the
radicand equals the square of a finite real witness with the same domain.
It retains separate guards on the input and output, including in
certificate replay.

No Verin wrong-value or domain-change witness appeared in the 183-input
rerun at `e8952807`. Only `6d50afc5` changed: 53 to 20 leaves, tying
`Simplify` and leaving a two-leaf gap against `FullSimplify`. The audit
agreed at 17 defined points and eight poles. Exactly, multiplying the
radicand by `(xyz)²` gives `(x²+y²+z²)²`, and the source requires all
three real coordinates to be nonzero. The result is therefore
`(x²+y²+z²)/(|x||y||z|)` on precisely that domain. All Verin calls
completed (longest 205.329 ms). The changed call took 1.185 ms against the
saved 55.038 and 280.231 ms; this was a quality rerun, not a new paired
speed comparison.

| Family | Larger / same / smaller vs Simplify | Larger / same / smaller vs FullSimplify | Excess vs Simplify | Excess vs FullSimplify |
|---|---:|---:|---:|---:|
| All (183 distinct inputs) | 38 / 103 / 41 | 51 / 108 / 19 | 120 | 337 |
| Rational | 24 / 28 / 5 | 26 / 27 / 1 | 67 | 159 |
| Radical | 14 / 26 / 26 | 25 / 26 / 12 | 60 | 257 |
| Exponential and logarithmic | 16 / 23 / 6 | 19 / 23 / 1 | 53 | 76 |
| Assumptions | 14 / 14 / 4 | 17 / 14 / 1 | 49 | 59 |
| Trigonometric | 13 / 43 / 9 | 16 / 46 / 3 | 43 | 72 |
| Complex | 3 / 13 / 10 | 7 / 18 / 1 | 19 | 98 |
| Hyperbolic | 2 / 6 / 3 | 4 / 6 / 1 | 7 | 23 |
| Piecewise | 1 / 2 / 1 | 1 / 2 / 1 | 5 | 5 |
| Algebraic | 0 / 3 / 4 | 0 / 4 / 3 | 0 | 0 |

Excess excludes witnessed reference domain extensions. Rational remains
the leading group against `Simplify`. The largest remaining same-domain
gaps are the closed angle quotient `b8234d17` (49 vs 38 leaves) and
collection of repeated positive-base powers in `0ee7280d` (51 vs 40).

The rerun at `3c0e8e0a`, with the new checker confined to multiplicative
quotient shapes, returned identical values and conditions on all 183
inputs (longest 157.283 ms). The ranking and audits are unchanged.


The final pole-order screen at `4584b4db` also returned identical values and
conditions on all 183 inputs (longest 142.691416 ms).

### Reciprocal waves on a shared phase

Two reciprocal tangents with exactly rotated coefficients and phases
can share one phase. The Euler checker reads bounded Gaussian
coefficients separately from the common composite phase. It compares
the original function poles as well as the reciprocal poles, so a
rewrite to `1/tanh(u)` cannot silently turn into the continuation
`coth(u)` at a zero of `cosh(u)`.

The changed closed quotient `b8234d17` fell from 49 to 38 leaves, tying
`Simplify`; `FullSimplify` remains smaller at 20. For the exact value,
write `z=(1+i)/√2`, `w=(1−i)/√2`, and `u=πz`. The four original cubic
denominators reduce to `−4w, −4z, 4z, 4w`. Collecting equal phases gives
`(π/2)(z/tan(u)+w/tan(πw))`. Since `w=−iz` and `tan(−iu)=−i tanh(u)`,
this equals `(πz/2)(1/tan(u)+1/tanh(u))`. Both parts of `u` are
nonzero, so neither sine nor cosine nor their hyperbolic counterparts
vanishes there. The independent audit also found exact value equality
and no pole discrepancy at this closed input.

No Verin wrong-value or domain-change witnesses appeared at `3d3206dd`.
This was the only changed answer in the 183-input rerun. The initial
`cosh` addition call hit the five-second wall cap; a retry on the same
binary, with the same cap, completed in 0.248 ms and reproduced its
previous value and conditions. The longest completed call was 213.628 ms.
The changed quotient took 5.416 ms against the saved 294.570 and
980.191 ms; these shared-load measurements are not a paired speed run.

| Family | Larger / same / smaller vs Simplify | Larger / same / smaller vs FullSimplify | Excess vs Simplify | Excess vs FullSimplify |
|---|---:|---:|---:|---:|
| All (183 distinct inputs) | 37 / 104 / 41 | 51 / 108 / 19 | 109 | 326 |
| Rational | 23 / 29 / 5 | 26 / 27 / 1 | 56 | 148 |
| Exponential and logarithmic | 16 / 23 / 6 | 19 / 23 / 1 | 53 | 76 |
| Assumptions | 14 / 14 / 4 | 17 / 14 / 1 | 49 | 59 |
| Radical | 13 / 27 / 26 | 25 / 26 / 12 | 49 | 246 |
| Trigonometric | 12 / 44 / 9 | 16 / 46 / 3 | 32 | 61 |
| Complex | 2 / 14 / 10 | 7 / 18 / 1 | 8 | 87 |
| Hyperbolic | 2 / 6 / 3 | 4 / 6 / 1 | 7 | 23 |
| Piecewise | 1 / 2 / 1 | 1 / 2 / 1 | 5 | 5 |
| Algebraic | 0 / 3 / 4 | 0 / 4 / 3 | 0 | 0 |

Excess excludes witnessed reference domain extensions. Rational remains
the leading group against `Simplify`, followed by exponential and
logarithmic. The largest individual same-domain gap is `0ee7280d`,
where collecting repeated positive-base powers leaves 51 vs 40 leaves.

### Collect larger repeated factors first

When two factors occur in the same number of summands, collect the
larger one first. This avoids collecting a small coefficient that hides
repeated powers in an inner sum. Identical factor handles are grouped;
the rewrite does not combine or change either power. Collection must
still reduce the simplifier's cost. The regression also checks exact
certificate replay.

No Verin wrong-value or domain-change witnesses appeared in the 183-input
rerun at `06e38d0d`; all calls completed (longest 168.971 ms). Two
answers changed. The integer-parameter expression `0ee7280d` fell from
51 to 38 leaves, against 40 for both references. The bases `2 ± √3`
are strictly positive, so the original powers are defined for every
integer exponent. Distributivity collects their coefficients without
changing that domain. The closed radical expression `8baa9dd6` fell
from 210 to 180 leaves, against 265 for `Simplify`; `FullSimplify`
did not complete within its cap. In the closed expression, write
`A = √(17−√17)`, `B = √(2(17+√17))`, `D = √2−√34`, and
`C = √(34+6√17−8B−DA)`. The denominator radicand groups
`(D−C)A/64+DC/128` as `DA/64+(D/128−A/64)C`. The two are equal
by distributivity and retain the same square root and denominator.
The independent audit checked the closed value and agreed on all
12 probes for the integer-parameter case.
The changed Verin calls took 0.410 and 0.267 ms respectively; this is
not a paired speed comparison.

| Family | Larger / same / smaller vs Simplify | Larger / same / smaller vs FullSimplify | Excess vs Simplify | Excess vs FullSimplify |
|---|---:|---:|---:|---:|
| All (183 distinct inputs) | 36 / 104 / 42 | 50 / 108 / 20 | 98 | 315 |
| Rational | 23 / 29 / 5 | 26 / 27 / 1 | 56 | 148 |
| Exponential and logarithmic | 15 / 23 / 7 | 18 / 23 / 2 | 42 | 65 |
| Assumptions | 13 / 14 / 5 | 16 / 14 / 2 | 38 | 48 |
| Radical | 12 / 27 / 27 | 24 / 26 / 13 | 38 | 235 |
| Trigonometric | 12 / 44 / 9 | 16 / 46 / 3 | 32 | 61 |
| Complex | 2 / 14 / 10 | 7 / 18 / 1 | 8 | 87 |
| Hyperbolic | 2 / 6 / 3 | 4 / 6 / 1 | 7 | 23 |
| Piecewise | 1 / 2 / 1 | 1 / 2 / 1 | 5 | 5 |
| Algebraic | 0 / 3 / 4 | 0 / 4 / 3 | 0 | 0 |

Excess excludes witnessed reference domain extensions. Rational remains
first. Its largest remaining individual gap, `b3a52b9c` (40 vs 31 leaves),
includes a `cot` call that Verin represents as a quotient. The next gap,
`08f01f2c` (8 excess leaves), is a cancellable rational and exponential
residual with source-domain restrictions.

### Cancel exponential residuals on their original domain

The 183-input remeasurement of `fefcc9ea` changed two answers.
Both became guarded zeroes. There were no wrong-value or domain-change
witnesses, and all Verin calls finished within the cap (longest 192.477
ms). The Mathematica references are unchanged.

| Input | Verin before → after | Simplify | FullSimplify | Verin time |
|---|---:|---:|---:|---:|
| `92f3bcc4` | 159 → 1 | 158 | timed out | 2.207 ms |
| `15927cf6` | 85 → 1 | 81 | 81 | 0.636 ms |

The measure counts value leaves; conditions are recorded and audited
separately. The independent audit agreed at 43 defined points and seven
undefined points for each answer. The changed-call times are unpaired.

For an exact check, put `t = u + v` and `L = Log[z]`. Every pair in
these two inputs has phases `−(t+L)²/t` and `−(t−L)²/t`, with a
coefficient `−z⁻⁴` on the second exponential. Their phase difference is
`−4L`; hence the ratio of the exponentials is `exp(−4L) = z⁻⁴`.
This uses an integer multiple of the existing logarithm, not a rule that
splits a principal logarithm. The source is defined exactly where each
logarithm argument and each distinct `t` are nonzero. The two zero
results retain precisely those conditions.

| Family | Larger / same / smaller vs Simplify | Larger / same / smaller vs FullSimplify | Excess vs Simplify | Excess vs FullSimplify |
|---|---:|---:|---:|---:|
| All (183 distinct inputs) | 34 / 104 / 44 | 49 / 108 / 21 | 93 | 311 |
| Rational | 21 / 29 / 7 | 25 / 27 / 2 | 51 | 144 |
| Assumptions | 13 / 14 / 5 | 16 / 14 / 2 | 38 | 48 |
| Radical | 12 / 27 / 27 | 24 / 26 / 13 | 38 | 235 |
| Exponential and logarithmic | 13 / 23 / 9 | 17 / 23 / 3 | 37 | 61 |
| Trigonometric | 12 / 44 / 9 | 16 / 46 / 3 | 32 | 61 |
| Complex | 2 / 14 / 10 | 7 / 18 / 1 | 8 | 87 |
| Hyperbolic | 2 / 6 / 3 | 4 / 6 / 1 | 7 | 23 |
| Piecewise | 1 / 2 / 1 | 1 / 2 / 1 | 5 | 5 |
| Algebraic | 0 / 3 / 4 | 0 / 4 / 3 | 0 | 0 |

Excess excludes witnessed reference domain extensions. Rational remains
first at 51 excess leaves. After the reciprocal-trigonometric notation
gap in `b3a52b9c`, the next rational case is `08f01f2c`, whose phases
contain both a principal root and its reciprocal.

### Read reciprocal principal powers in exponential phases

The 183-input remeasurement of `fee0af1d` changed only `08f01f2c`.
It fell from 132 leaves to one guarded zero, against 124 for
`Simplify`; `FullSimplify` timed out. The independent audit matched all
32 defined and 18 undefined probes. There were no wrong-value or
changed-domain witnesses. All Verin calls completed (longest 169.910
ms); the changed call took 0.335 ms, not a paired speed comparison.

For the exact check, write `t = b−c`, `A = a√t`, `P = exp(wt)`,
`z = dP/e`, and `L = Log[z]`. The difference between the phases
`−(A/2+L/A)²/2` and `−(A/2−L/A)²/2` is `−L`.
Thus their exponential ratio is `exp(−L) = e/(dP)`, exactly the
factor multiplying the second exponential in the residual. The
original domain requires nonzero `a`, `t`, `d`, and `e`; the retained
conditions also record the nonzero logarithm argument and nonzero
`π`, which already follow. No split of a principal logarithm or
product of roots is needed. Within the exact phase proof, a negative
rational power is the reciprocal of the corresponding positive power
on the original nonzero-base domain.

| Family | Larger / same / smaller vs Simplify | Larger / same / smaller vs FullSimplify | Excess vs Simplify | Excess vs FullSimplify |
|---|---:|---:|---:|---:|
| All (183 distinct inputs) | 33 / 104 / 45 | 49 / 108 / 21 | 85 | 311 |
| Rational | 20 / 29 / 8 | 25 / 27 / 2 | 43 | 144 |
| Assumptions | 13 / 14 / 5 | 16 / 14 / 2 | 38 | 48 |
| Trigonometric | 12 / 44 / 9 | 16 / 46 / 3 | 32 | 61 |
| Radical | 11 / 27 / 28 | 24 / 26 / 13 | 30 | 235 |
| Exponential and logarithmic | 12 / 23 / 10 | 17 / 23 / 3 | 29 | 61 |
| Complex | 2 / 14 / 10 | 7 / 18 / 1 | 8 | 87 |
| Hyperbolic | 2 / 6 / 3 | 4 / 6 / 1 | 7 | 23 |
| Piecewise | 1 / 2 / 1 | 1 / 2 / 1 | 5 | 5 |
| Algebraic | 0 / 3 / 4 | 0 / 4 / 3 | 0 | 0 |

Excess excludes witnessed reference domain extensions. Rational remains
first. After the `b3a52b9c` notation gap, `b08feb63` has a seven-leaf
excess: positive radicals occur in the denominator of the inverse
trigonometric argument as well as in its outer coefficient.

### Collect fractional power content under a positive-base assumption

At `bfd0f284`, all 183 Verin calls completed, with no wrong-value or
changed-domain witnesses. The only change was `b08feb63`, from 38 to
33 leaves, against 31 for `Simplify` and 30 for `FullSimplify`.
The independent audit agreed on all 24 probes. The changed call took
0.129 ms (unpaired); the longest Verin call took 177.442 ms.

With `x`, `y`, and `z` positive, the original inverse tangent has
`x^(3/2) + y√x` in its argument's denominator. Extracting `√x`
gives `√x (x+y)`, so the denominator can be combined as `√(x(x+y))`.
Both are strictly positive under the stated assumptions. The inverse
tangent still receives the same complex argument, so no new branch
identity or restriction is needed. The outer coefficient is unchanged.

| Family | Larger / same / smaller vs Simplify | Larger / same / smaller vs FullSimplify | Excess vs Simplify | Excess vs FullSimplify |
|---|---:|---:|---:|---:|
| All (183 distinct inputs) | 33 / 104 / 45 | 49 / 108 / 21 | 80 | 306 |
| Rational | 20 / 29 / 8 | 25 / 27 / 2 | 38 | 139 |
| Assumptions | 13 / 14 / 5 | 16 / 14 / 2 | 33 | 43 |
| Exponential and logarithmic | 12 / 23 / 10 | 17 / 23 / 3 | 29 | 61 |
| Trigonometric | 12 / 44 / 9 | 16 / 46 / 3 | 27 | 56 |
| Radical | 11 / 27 / 28 | 24 / 26 / 13 | 25 | 230 |
| Complex | 2 / 14 / 10 | 7 / 18 / 1 | 8 | 87 |
| Hyperbolic | 2 / 6 / 3 | 4 / 6 / 1 | 7 | 23 |
| Piecewise | 1 / 2 / 1 | 1 / 2 / 1 | 5 | 5 |
| Algebraic | 0 / 3 / 4 | 0 / 4 / 3 | 0 | 0 |

Excess excludes witnessed reference domain extensions. Rational remains
first. Besides the reciprocal notation gap, `9356d371` and `3e4f8c5f`
each have five excess leaves against `Simplify`.

### Separate an affine polynomial part from a proper fraction

At `5613c565`, all 183 Verin calls completed, with no wrong-value or
changed-domain witnesses. The only change was `9356d371`: 47 to 30
leaves, against 42 for `Simplify` and 40 for `FullSimplify`.
The independent audit proved value equality and matched all 47 defined
and three undefined probes. The changed call took 0.919 ms (unpaired);
the longest Verin call took 268.142 ms.

Write the denominator as `D = x + yz`. The numerator is
`D [ab − c(d+e)] + y(f−ce)` by distributivity. Taking the coefficient of
`x` gives the polynomial part `ab − c(d+e)`; evaluating the numerator
at `x = −yz` gives the remainder `y(f−ce)`. Neither operation expands
polynomials in the other variables. The remainder stays over the
original denominator, so the pole at `D = 0` remains excluded. An
independent rational-function check verifies value and domain before
accepting a smaller result.

| Family | Larger / same / smaller vs Simplify | Larger / same / smaller vs FullSimplify | Excess vs Simplify | Excess vs FullSimplify |
|---|---:|---:|---:|---:|
| All (183 distinct inputs) | 32 / 104 / 46 | 48 / 108 / 22 | 75 | 299 |
| Assumptions | 13 / 14 / 5 | 16 / 14 / 2 | 33 | 43 |
| Rational | 19 / 29 / 9 | 24 / 27 / 3 | 33 | 132 |
| Exponential and logarithmic | 12 / 23 / 10 | 17 / 23 / 3 | 29 | 61 |
| Trigonometric | 12 / 44 / 9 | 16 / 46 / 3 | 27 | 56 |
| Radical | 11 / 27 / 28 | 24 / 26 / 13 | 25 | 230 |
| Complex | 2 / 14 / 10 | 7 / 18 / 1 | 8 | 87 |
| Hyperbolic | 2 / 6 / 3 | 4 / 6 / 1 | 7 | 23 |
| Piecewise | 1 / 2 / 1 | 1 / 2 / 1 | 5 | 5 |
| Algebraic | 0 / 3 / 4 | 0 / 4 / 3 | 0 | 0 |

Excess excludes witnessed reference domain extensions. Rational and
assumptions now tie for the largest excess against `Simplify`. They
share the reciprocal notation gap and the remaining integer phase
selector gap.

## OpenSymbolicRules search moves

`strategy="search"` uses the pinned [OSR](osr.md) Trigonometry rules when
`trig` or `trig.matching` is selected, and the Algebra rules when `rational`
is selected. The default method selection includes both packs. The matcher
works on unary and binary canonical calls, including either order of a
binary sum or product. It does not partition flattened n-ary calls.
A move requires a certified record for the operand domain, facts proving
its conditions, and an independent exact, domain-preserving check in Verin.
An unsupported match or an inconclusive check leaves the e-class unchanged.

An OSR move can grow a child: expanding `sin(2x)` inside
`sin(2x)^2 + 4 sin(x)^4 − 4 sin(x)^2` exposes the constant `0`, even though
`sin(2x)` alone keeps its smaller spelling under the default cost. Neither
the fixed-point passes nor the portfolio use these external rules. The
rule indexes are built at compile time. Search defers overlapping
external trig rules until the native angle search stalls, then tries them
and transports their results through the existing graph without scanning
another native layer. Only a smaller extraction, not switching rule packs,
restarts the ordinary progress window. Reaching the extraction floor skips
any outstanding proposals.
The search report and `rewrite_chain` certificate cite the winning path's
`OSR.Trigonometry.*` and `OSR.Algebra.*` theorems, including through
congruence. The checker recognizes the pinned names as external provenance;
it still checks the steps and claim with the existing evidence levels.
The external names are not imported into Lean replay.

## Next steps

- More checked rules as their method packs become available.
