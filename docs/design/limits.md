# Limits

As built 2026-12-17 in `verin-calculus` (`crates/calculus/src/limit/`) on the
`limits` branch. Approved and followed: the symrs `Expression.limit` page
(`e.limit(variable, to, side="both")`, `to` and `side` by keyword, the
variable's domain deciding sequence limits, cases for parameters, "outcomes
stay distinct", no interval values) and Verin's decisions that failures and
partial answers live in the value ([integration](integration.md), the
solve decision in [open questions](open-questions.md)). `NoLimit` is a value, not an exception.
Other proposals are listed in [open questions](open-questions.md#limits-2026-12-17).

## Operation

| Python | Rust |
|---|---|
| `e.limit(x, to=0, side="both")` | `ctx.limit(e, x, LimitOptions { to, side })` |

- `to` is required (a value, `infinity`, or `-infinity`); without it the call
  raises `InvalidArgument` naming `to`, as `series_expansion` does for
  `up_to`. `complex_infinity` raises (no direction; not supported yet).
- `side`: `"both"` (the default), `"left"`, `"right"`. At `±∞` it must stay
  `"both"`. Misspelled sides raise and list the choices.
- A real variable approaches along the reals: `"both"` means the two
  one-sided limits agree. A complex variable approaches through a punctured
  complex neighborhood for `"both"`, along the real line for one side.
- An integer variable gives the limit of a sequence; it may only tend to
  `±∞` (`InvalidArgument` otherwise), and a function limit that does not
  exist is never reported for it (`sin(πn) → 0` although `sin(πx)` has no
  limit), so that case stays unevaluated.
- Eager with a lazy form, cacheable (declared in
  `crates/declarations/src/areas/calculus.rs`).

### Open question: sides at the edge of a restricted domain

A real variable may be known to be positive, yet `side="both"` still asks
for a two-sided real limit. At a boundary this can make the branch analysis
use an approach that contradicts the facts about the variable. For instance,
`abs(p)/p` and `1/p` do not currently use a consistent
interpretation of `side="left"` for positive `p` at `0`.

Until that is decided, a point that the declared sign excludes is not
evaluated: `abs(p)` is stored as `p` for positive `p`, so its limit at `-1`, at
`-∞`, or at `0` from the left would be that of another function. The limit stays
unevaluated there, and a symbolic point `a` adds the condition
`a ≥ 0`. `side="both"` at `0` keeps its present meaning.

Recommendation: interpret limits relative to the declared domain. For a
finite real point, `"both"` should use each side that accumulates at the
point and compare them only when both exist. An explicit side with no
points arbitrarily close should be invalid input, not a proved `NoLimit`.
The operation and its checker need the same rule, including what to do if
admissibility cannot be decided for a symbolic domain or approach point.
This changes the existing two-sided contract and needs a decision before
implementation.

## Outcomes

| Outcome | Value | Example |
|---|---|---|
| finite | the value | `(sin(x)/x).limit(x, to=0)` is `1` |
| infinite, real direction | `∞`, `-∞` | `(1/x).limit(x, to=0, side="right")` is `∞` |
| modulus → ∞, no direction | `complex_infinity` | `(1/x).limit(x, to=0)` for complex `x` |
| depends on a real parameter's sign | a piecewise value | `(x**a).limit(x, to=0, side="right")` is `Piecewise((0, a > 0), (1, a = 0), otherwise=∞)` |
| holds only under a condition | `Piecewise((value, condition), otherwise=limit(...))` | `log(x).limit(x, to=a)` is `Piecewise((log(a), ¬(a ∈ NonpositiveReals)), otherwise=limit(log(x), x, a))` |
| proved not to exist | `no_limit(e, x, to[, side], evidence)` | real `x`: `(1/x).limit(x, to=0)` is `no_limit(1/x, x, 0, one_sided_limits(-∞, ∞))` |
| undecided | `limit(e, x, to[, side])`, `is_complete()` false | `exp(a*x).limit(x, to=infinity)` for complex `a` |

Invalid input (not a symbol, no `to`, a misspelled side, a side at `±∞`, an
integer variable at a finite point) raises `InvalidArgument`.

**Approved 2026-12-18: proved nonexistence is a value.** It is a complete
answer, distinct from an undecided `limit(...)`. It can appear in a piecewise
branch, be printed, parsed and saved. Python exposes it as `NoLimit`, an
`Expression`, not an exception:

- `no_limit(e, x, to[, side], one_sided_limits(left, right))` gives
  `result.left` and `result.right`; `result.bounds` is `None`.
- `no_limit(e, x, to[, side], oscillation_bounds(low, high))` gives
  `result.bounds` as `[low, high]`; `result.left` and `result.right` are
  `None`. The interval describes the oscillation, not a limit value.

```python
from verin import Expression, NoLimit, Reals, Symbol

x = Symbol("x", domain=Reals)
result = (1 / x).limit(x, to=0)
assert isinstance(result, NoLimit)
assert result.left == Expression.parse("-∞")
assert result.right == Expression.parse("∞")
```

The same outcome applies to [sums](sum.md) and [products](product.md). Paths
for multivariable limits are not built. The existing checker still determines
which limit results have evidence; the value class does not promote it.

`no_limit(...)` has no facts, so arithmetic keeps it as built
(`no_limit(...) + 1` stays a sum), as the unevaluated integral does.

**What an infinity means for complex values.** `∞` says that the modulus
tends to infinity and the direction `f/|f|` to `1`; `-∞` the same with `-1`.
The imaginary part may diverge too: `log(x)·exp(-x)` at `-∞` is
`(log|x| + πⅈ)·exp(|x|)`, whose limit is `∞`. For real values this is the
usual meaning. `complex_infinity` claims only that the modulus tends to
infinity: `exp(x + 4ⅈ)` has the direction `exp(4ⅈ)`. It is also the answer
where the direction is not known to be real, so it does not contradict `±∞`
from the other side: `exp(z + 1/x) + exp(-1/x)` at `0` is undecided (for
`z = 0` the limit is `∞`), and `no_limit` needs a direction that is proved
not to be real, by an enclosure of its imaginary part.

## Methods

Cheapest first (`limit/mod.rs`):

1. **Continuity** (`limit/continuity.rs`): where the expression is
   continuous at a finite point, its value there. Continuity is read from
   the syntax: sums, products, natural powers, `exp`, `sin`, `cos`,
   `sinh`, `cosh`, `|u|` everywhere; `1/u`, `tan`, `tanh` where the
   denominator is nonzero at the point; `log`, `sqrt`, and powers with an
   exponent not known to be an integer where `¬(u(a) ∈ NonpositiveReals)`;
   the inverse functions where their cut expression from the
   [derivatives table](derivatives.md#branch-cuts-as-built-2026-12-17) is
   off the cut. These are the open sets of the derivative guards, so the
   condition at the point holds nearby (`ContinuousAt` in Mathlib). Along
   a real variable with a real argument, only `u(a) ≠ 0` is needed (the
   real-path alternatives: the path stays on the real line, where the
   principal branch is continuous, including on the cut). A condition
   decided false ends the fast path; one left open (a symbolic point)
   becomes the condition of a piecewise answer.
2. **Leading term of an expansion** (`limit/expansion.rs`, using
   `series/leading.rs`): `c·t^e` with `c` a polynomial in `log t`.
   `e > 0` gives `0`; `e = 0` without `log t` gives `c`; otherwise the
   modulus tends to `∞` in the direction of the top coefficient
   (`c_K·(-1)^K` on a one-sided path where `log t → -∞`). Every coefficient
   the series engine reports is exact, so the first nonzero one is the
   true leading term even when cancellation stops an expansion short; only
   an expansion with no nonzero coefficient through `t⁰` and a remainder
   not beyond it is retried. Rational and algebraic functions, poles,
   branch points (Puiseux), and log-series at finite points and at `±∞`.
   With `log t` in a denominator (`log(x + 1)/log(x)`) the leading
   coefficient still varies: for `e > 0` the limit is `0`, otherwise the
   next method decides.
3. **Gruntz's algorithm** (`limit/gruntz/`) for exp-log functions at `+∞`:
   one-sided limits at `a` become `x = a ± 1/y`, `-∞` becomes `x = -y`,
   with `y` a fresh positive real symbol; powers whose exponent mentions
   `y` (or is not rational) become `exp(w·log b)`. Then the most rapidly
   varying set Ω (`mrv.rs`), the rewrite in `ω = exp(G) → 0⁺`
   (`rewrite.rs`), and the leading term in `ω` from the series engine with
   `log ω` replaced by its value `G` (so `log ω` is an ordinary coefficient
   and `exp(c·log ω + …)` expands), and the eventual sign (`sign.rs`).
   Where that is undecided, hyperbolic functions are written with
   exponentials, then special functions are replaced by exp-log asymptotic
   equivalents (`equivalent.rs`). Details below.
4. **Two sides** (`two_sided` in `limit/mod.rs`): the two-sided expansion
   first; otherwise the one-sided limits. A real variable: equal sides are
   the limit, provably different ones are `no_limit(…,
   one_sided_limits(left, right))`. A complex variable: different real
   sides prove nonexistence; equal ones prove nothing about other
   directions (`log(x)` at `-1` is `iπ` from both real sides and `-iπ`
   from below), so the limit stays unevaluated.
5. **Oscillation**: `sin(u)` or `cos(u)` with a real `u → ±∞` takes every
   value in `[-1, 1]` arbitrarily far out (a continuous `u` passes every
   multiple of `π/2`): `no_limit(…, oscillation_bounds(-1, 1))`. This is for
   the whole expression; a bounded factor times one that tends to 0
   (`sin(x)/x`) is a later fallback, and sums and products are left to 6.
6. **Expansion in a scale** (`beyond_leading_terms`, last, and proposed):
   the [multiseries expansion](asymptotics.md), which keeps the later terms
   of special functions when the leading ones cancel
   (`Γ(x + 1/2)/Γ(x) - √x → 0`), then limits superior and inferior
   (`x·sin(x)` has none, with the bounds `-∞` and `∞`). No Lean theorem
   states either, so an answer that uses them cites nothing. Where the sign
   of a parameter is asked for, the cases are stated only if they decide
   something for a nonzero value. An undecided limit costs these searches as
   well, up to a fixed limit of work.

The series engine's search for a leading term also has a limit of work, in
products of terms of its coefficients: a difference that is zero in disguise
cancels at every length.

### Gruntz, as built

- **Comparisons with `y`.** `exp(h)` against `y` is decided from the
  expansion of `h` at `+∞`: `h ~ c·y^e·(log y)^k` with `e > 0`, or `e = 0`
  and `k ≥ 2`, is faster than `log y`; `k = 1` is as fast. Comparing through
  `lim h/log y` alone moves `y` up into `exp(y)` and asks the same question
  again (an infinite recursion SymPy avoids by declaring the exponential
  faster without comparing, which is wrong for `exp(√log y)`). Other
  comparisons are `lim log f/log g` by recursion.
- **Which functions may be compared.** A call varies no faster than its
  arguments only where that is known (`growth.rs`); `sinh(y)` and `Γ(y)`
  vary faster, and leaving that out gave `sinh(x)·exp(-x) → 0`. Sums,
  products, constant powers, `log`, `sqrt`, and `|u|` are tame. So is a
  function from the named list at finite limits of its arguments, where its
  singularities are poles, algebraic, or logarithmic. At `±∞` the list is
  the inverse trigonometric and hyperbolic functions, `log_gamma`,
  `polygamma`, `logarithmic_integral`, and `lambert_w` on the principal
  branch. Every other call leaves the limit undecided.
- **Functions without a lower bound.** `sin(y)` has zeros arbitrarily far
  out and `erfc(y)` decays faster than `exp(-y)`. They are bounded, so
  `exp(-y)·sin(y) → 0`; but they may not stand in a denominator or a
  logarithm unless the whole base stays away from zero, and the sign of a
  leading coefficient holding one is not read. `exp(-y)/sin(y)` and
  `exp(y)·J₀(y)` stay undecided.
- **Equivalents.** `f ~ g` (`f/g → 1`) keeps products, quotients, and
  constant powers, and a sum whose dominant terms do not cancel. The table
  in `equivalent.rs` has the leading terms of `Γ`, `log_gamma`, polygamma,
  `Γ(s, ·)`, `erfi`, `erfc`, `Ei`, `Shi`, `Chi`, `li`, `Ai`, `Bi`, `I_ν`,
  `K_ν`, and `W₀` at real infinity (`Γ(x)·exp(-x) → ∞`,
  `I₀(x)·exp(-x) → 0`). Cancellation below the leading term is undecided.
- **Tails.** `sine_integral` and the other integral functions with a finite
  value at infinity are read by that value inside a larger expression too
  (`exp(-x)/sine_integral(x) → 0`).
- **Exact forms** (`forms.rs`), tried before the equivalents: hyperbolic
  functions as exponentials, `arctan u = ±π/2 - arctan(1/u)` for
  `u → ±∞`, the logarithmic forms of `arsinh`, `arcosh`, and `artanh`, and
  values of `Γ` and `log_gamma` whose arguments differ by integers, by the
  recurrence (`Γ(x + 1)/Γ(x) - x → 0`).
- **A real exponent.** `ω = exp(G)` is a positive real, and `log ω = G`,
  only for a real `G`, so `G` must be known to be real on a tail
  (`real.rs`). A constant added to it is split off:
  `exp(y + 4ⅈ) = exp(4ⅈ)·ω⁻¹`. Any other exponent (`y + ⅈ·log(y)`) leaves
  the limit undecided.
- **Rewrite.** The element of Ω containing no other element gives
  `G = ±(its argument)` with `G → -∞`; each element `exp(h)` becomes
  `exp(h - c·G)·ω^c`, `c = lim h/G`, innermost first; the result must not
  contain an element of Ω any more.
- **Guards.** `u ≠ 0` (from cancellation at construction, and for every
  coefficient a series divides by) holds near `+∞` where the leading
  coefficient of `u` is nonzero, down to a constant (`real.rs`). A constant
  with a parameter in it becomes a condition of the answer. Any other guard
  that mentions `y` makes the step undecided.
- **Bounds.** Nesting depth 40, 4,000 limit computations per call, 8 moves
  up, probes up to `t⁶⁴` for a leading term; running out is undecided,
  never an answer. A leading coefficient that is zero in disguise (sign `0`)
  is undecided too.
- **Exponents that are not rational** (`limit/gruntz/generalized.rs`).
  `3^x` against `5^x` gives `ω^(log 3/log 5)` (thesis 8.12), and 8.5 gives
  `ω^(1 - 1/e)`; the series engine's exponents are rationals. When it can't
  expand, a small calculus reads each node as `c·ω^e·(1 + O(ω^δ))` with `e`
  any real constant: products add exponents; a sum takes its least
  exponents, compared by the sign of their difference, and its leading
  coefficients must not cancel; `exp(u)` needs `e ≥ 0` for `u`; `log` gives
  `log c + e·log ω`. Anything else (another function of `ω`, a cancelling
  sum, an order it can't decide) is undecided. It cites
  `Verin.Rules.limitGeneralizedLeadingTerm`.
- **Signs of constants** (`limit/enclosure.rs`): from exact values and
  facts, then from guaranteed enclosures. Ball arithmetic for sums,
  products, and powers, and the functions' own enclosure hooks for calls,
  at 64, 256, and 1,024 bits. A sign is read only when the ball excludes
  zero, so it is never a guess; a constant that is zero stays undecided.
  This decides 8.14 (`log 5 − log 3` and similar).

## Parameters

When a method needs the sign of a real symbol (by its facts) it stops with
that symbol, and the operation splits: the limit with the symbol replaced by
a fresh positive symbol, by `0`, and by a fresh negative symbol, each put
back, as `Piecewise((L₊, a > 0), (L₀, a = 0), otherwise=L₋)`, nested at most
three deep (deeper: unevaluated). For a fixed real exponent, a positive
real base tending to zero uses this split even when the base vanishes at
the finite endpoint. The one-sided leading term can establish positivity
for shifted or composed bases, such as `2 - x` as `x → 2⁻`. The real-power
rule does not apply across a branch cut. A branch whose input is undefined (`1/a`
at `a = 0`) is left out, and then `a < 0` stays a condition (no otherwise
branch). Complex parameters are not split (the answer would need
`real_part(a)` cases and directed infinities): those limits stay
unevaluated. Signs of constants come from exact values and facts, then
from guaranteed enclosures (above): `exp(x·(log(2) − 1))` tends to `0`.

Where a method divides by a coefficient with a parameter in it, or takes a
root of one, the answer holds only where that coefficient is not zero, and
says so, also when the answer is `0`: `1/(s·x + 1)` at `∞` is
`Piecewise((0, s ≠ 0), otherwise=limit(…))`. The series engine records these
coefficients (`series/requirements.rs`), and `limit/conditions.rs` drops the
conditions that are known or that the value states by being undefined there
(`1/s`). A coefficient that can't be told from zero at sample values of the
parameters (`sin(s)² + cos(s)² - 1`) leaves the limit undecided: the
condition would exclude everything.

## Certification

Claim and certificate kind `limit`, payload `[expression, variable, to,
side, result]`, citing the rule theorems the steps used. The checker
`limit_leading_terms` (`crates/checking/src/checkers/limits/`, name
proposed) recomputes the limit from leading terms by code that shares
nothing with the engine's methods, and compares it with the claim. It
covers inputs without parameters and results without guards:

| Answer | Check (built) | Level |
|---|---|---|
| unevaluated `limit(...)` | claims nothing | `verin_proved` |
| at a finite point: continuity, removable singularities, poles (`jets.rs`) | [Stage 6](checker-extraction.md#stage-6-as-built-series-and-limit-jets): compare the germ to the closed answer, or verify the proposed pole after scaling by the local coordinate to the pole order. Both real sides are checked independently for a two-sided pole. The older forward-mode quotient jets are a numerical fallback. | `verin_proved` on extracted success; at most `numerically_checked` on fallback (including boxes such as `log(x)` at `2`) |
| rational function at `±∞` (`rational.rs`) | degrees and leading coefficients propose an answer; the extracted checker rechecks it in the signed reciprocal chart | `verin_proved` on extracted success; at most `numerically_checked` otherwise |
| Other methods, e.g. `x·log x`, `x^x` at `0⁺`, `exp(−1/x)` | outside the O(t) residual test or no regular jet | `unsupported` |
| `no_limit` by oscillation | (engine) the sub-limit `u → ±∞` and continuity of `u` on a tail (an exp-log `u`) | `unsupported` in the checker |

A disagreement refutes the claim (`ClaimRefuted`). Tests: the engine's
answers are confirmed, and wrong values, directions, and infinities are
refuted (`limit::certificates`).

The sparse series checker supports valuations, logarithms and fractional
powers on a fixed lattice, but its bounds for a fixed parameter do not
justify substituting a varying `y` in a Gruntz expansion. That requires
uniform bounds or a separate estimate of the specialized remainder.
Then each Gruntz step is a series claim plus the rewrite
identity `exp(h) = exp(h − c·G)·ω^c` (exact) and the sub-limits
`c = lim h/G` (recursively). A one-sided limit onto a cut along a complex
variable is not checked either: the jets' cut rule asks for an argument
real by its facts.

Evaluating `f` along a sequence approaching the point is evidence, not
proof: at most `numerically_checked`, and never used to decide.

**Lean.** The existing series rules apply to the expansions the limit reads
(`Verin.Rules.seriesRealPath`, `seriesSlitPlane`, `seriesSplitPositive`,
`seriesSplitNearPositiveAxis`, `seriesPowerAsExponential`; see
[series](series.md#certification)). The limit rules in `lean/Verin/Rules/` prove the following
implications; citing one does not prove its hypotheses.

- `Limits.lean`: `limitContinuous` and `limitContinuousWithin` restrict
  continuity to punctured or one-sided approaches. `limitSlitPlane`,
  `limitRealPath`, `limitCut` and `limitNegativeRealLog` handle log and
  powers. The negative real axis belongs to the upper lip; the lower lip
  requires a strictly negative imaginary part. `limitContinuousQuotient`
  proves nearby definedness from the nonzero guard at the point.
- `LimitLeading.lean`: `limitLeadingTerm` assumes the difference from
  `c·t^e·(log t)^k` is little-o of the monomial as `t → 0⁺`. A positive
  exponent gives zero and `e = k = 0` gives `c`. Otherwise a nonzero
  coefficient gives `atTop` or `atBot` according to `c·(−1)^k`.
  `limitAtInfinity` transports the result via `t = ±1/x`.
  `limitVanishes` covers a positive-order Big O tail; `limitComplexInfinity`
  takes a monomial diverging in norm and proves divergence in norm.
- `limitTwoSided` glues the real sides, including for extended-real targets.
  `limitDifferentSides` refutes convergence; `limitComplexRestriction`
  lets a real path refute a complex limit, not establish one.
  `limitCases` eliminates the three real sign branches.
- `LimitOscillation.lean`: `limitOscillationBounds` and `limitOscillation`
  require continuity on a tail **as well as** divergence to either infinity.
  The sub-limit alone is insufficient:
  `2π⌊x⌋` skips whole periods (see `Verin/MustFail/Limits.lean`).
- `gruntzRewrite` uses the implementation's `ω = exp(G)` and exponent `c`;
  `gruntzRewriteNeg` uses `ω = exp(−G)` and exponent `−c`.
  `gruntzRewriteLower` proves that the remaining factor is of a lower class.
- `GruntzTerms.lean` and `GruntzComparison.lean`: see "Gruntz steps" below.

`crates/checking/src/lean/limits.rs` independently replays finite rational
answers at either real infinity for univariate rational functions with no
extra denominator guards. `limitRational` checks the reversed-polynomial
identities, eventual nonvanishing and the quotient at zero. For example,
`(x+1)/(2x+3)` tends to `1/2`. This does not need the series checker.

### Gruntz steps

The scale is `ω = exp(G)`, `G → -∞`. A coefficient `c` is **slow** if
`c = O(ω^(-ε))` for every `ε > 0`. `gruntzLowerClass` derives this for both
`c` and `1/c` from `log ‖c‖ / G → 0`, which is Gruntz's comparison, if `c` is
nonzero near the limit. That last condition is a hypothesis: the theorems
do not prove Hardy's dichotomy for exp-log functions, that one is either
zero or nonzero on a whole tail.

| Step | Theorem | Condition |
|---|---|---|
| Products | `limitGeneralizedProduct` | none on the coefficients |
| Sums, any number of equal least exponents | `limitGeneralizedSum` | the coefficients don't cancel; the reciprocal of their sum is slow |
| Sums with one least exponent, whose coefficient may vanish | `limitGeneralizedSumError`, `limitGeneralizedProductError`, `limitGeneralizedErrorLimit` | slow coefficients |
| Integer and real powers | `limitGeneralizedIntegerPower`, `limitGeneralizedPower` | nonzero coefficient for a negative integer power, positive for a real power |
| `exp` of an exponent `> 0` or `= 0` | `limitGeneralizedExpSmall`, `limitGeneralizedExp` | the coefficient is slow |
| `log` | `limitGeneralizedLog` | `log c + e·log ω` is nonzero with a slow reciprocal |
| Guards `f ≠ 0`, which then don't change a limit | `limitEventuallyNonzero` | nonzero coefficient |
| The limit | `limitGruntz`, `limitGruntzDirection` | nonzero coefficient of a lower class |
| `y → exp(y)`; `x = a ± 1/y` | `gruntzMoveUp`, `limitOneSidedPath` | none |

At exponent zero the result is `f ~ c`, so an infinite limit of `c` is
covered too. Without slowness the rule is false: `1 = ω⁻¹·ω`
([counterexamples](../../lean/Verin/MustFail/LeadingTerms.lean)).
Complex exponents of a power have no theorem; they decide no limit except
at `e = 0`.

`LimitEquivalents.lean` proves the algebra of `limit/gruntz/equivalent.rs`
(products, powers, the dominant term of a sum, `log`) and four rows of its
table: `erfc`, the principal Lambert function, `arsinh`, and `arcosh`.
`DerivativeGrowth.lean` proves l'Hôpital's rule at `∞/∞` for equivalents
(`limitEquivalentFromDerivative`) and from it the rows for `erfi`, `Ei`,
`li`, `Shi`, and `Chi` at `+∞`. They assume the derivative on a tail, which
fixes the function up to a constant, and a constant doesn't matter here.
No rule cites these rows yet.
**The rows for `Γ`, `log Γ`, polygamma, the upper incomplete `Γ`, Airy,
and Bessel, and the rows at `-∞`, rest on DLMF only.**
Tails of `Si`, `Ci`, the Fresnel integrals, and other functions are in
[special function theorems](special-function-theorems.md).

`LimitSides.lean` has `limitSideAbsent` (no limit on one side refutes the
two-sided one), `limitComposition`, `limitSqueeze`, `limitSqueezeNorm`, and
`limitPositivePower` with its complex form.

## Speed

Workload `sympy-test:series/tests/test_gruntz.py::test_gruntz_evaluation`
(`benchmarks/workloads/sympy-limits.json`, program `limits::gruntz_evaluation`):
the test's nineteen limits, checked against the values it states (those of
Gruntz's thesis). 85.8 million instructions on 2026-12-17 against symrs's
1,378 million (16× faster) and SymPy's 34,872 million (406× faster); the
references are the stored slow-corpus runs of the whole test. The other
blocked limit items (`test_issue_10801`, `test_issue_16722`) need `binomial`
and `gamma` asymptotics.

Wall time per item before 8.5, 8.12, and 8.14 were decided, 2026-12-17, on
a loaded machine (not a benchmark: no instruction counts). Verin: a release test build, with a fresh workspace
and parsing included. symrs: `gruntz(e, x, oo)` on built expressions, median
of five. symrs agrees with every stated value.

| Thesis item | Verin | symrs | Verin is |
|---|---:|---:|---|
| 8.2 | 927 µs | 11,643 µs | 13× faster |
| 8.3 | 651 µs | 24,866 µs | 38× faster |
| 8.6 | 587 µs | 45,366 µs | 77× faster |
| 8.7 | 229 µs | 16,677 µs | 73× faster |
| 8.8 | 179 µs | 12,215 µs | 68× faster |
| 8.9 | 351 µs | 76,385 µs | 218× faster |
| 8.10 | 477 µs | 17,653 µs | 37× faster |
| 8.11 | 472 µs | 48,317 µs | 102× faster |
| 8.13 | 197 µs | 1,420 µs | 7× faster |
| 8.15 | 2,396 µs | 44,011 µs | 18× faster |
| 8.16 | 270 µs | 21,920 µs | 81× faster |
| 8.17 | 179 µs | 10,976 µs | 61× faster |
| 8.19 | 98 µs | 41,080 µs | 421× faster |
| 8.20 | 377 µs | 190,335 µs | 506× faster |
| another | 185 µs | 7,716 µs | 42× faster |

## Relation to SymPy

`limit(e, x, 0)` is `e.limit(x, to=0)`, but SymPy's default direction is
from the right (`dir="+"`), Verin's is both sides. `dir="-"` is
`side="left"`, `"+-"` is `"both"`. SymPy returns `AccumBounds(-1, 1)` for
`limit(sin(x), x, oo)` and `oo` for `limit(1/x, x, 0)`; Verin returns
`no_limit(...)` values with the evidence. `gruntz(e, x, oo)` is
`e.limit(x, to=infinity)`; `limit_seq` is an integer variable.
