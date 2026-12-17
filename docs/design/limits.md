# Limits

As built 2026-12-17 in `cedar-calculus` (`crates/calculus/src/limit/`) on the
`limits` branch. Approved and followed: the symrs `Expression.limit` page
(`e.limit(variable, to, side="both")`, `to` and `side` by keyword, the
variable's domain deciding sequence limits, cases for parameters, "outcomes
stay distinct", no interval values) and Cedar's decisions that failures and
partial answers live in the value ([integration](integration.md), the
solve decision in [open questions](open-questions.md)). Everything else is
**proposed** (see [open questions](open-questions.md#limits-2026-12-17)),
including one **reversal**: a limit proved not to exist is a value, not the
approved `NoLimit` exception.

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

**Proposed: proved nonexistence is a value.** The approved design raises
`NoLimit`. Cedar has since decided "fewer exceptions are good": partial and
failed answers are values (`integral(...)`, unsolved `solve(...)` cases).
A proved nonexistence is a decided mathematical answer, so it is a value
too, and it keeps the approved evidence:

- `no_limit(e, x, to[, side], one_sided_limits(left, right))`: the
  approved `NoLimit.left` and `.right`;
- `no_limit(e, x, to[, side], oscillation_bounds(low, high))`: the approved
  `.bounds` (every value between them is approached arbitrarily close to the
  point);
- paths for multivariable limits when those exist.

Why a value: it composes (`Piecewise` branches can be "no limit" for some
parameters, as `(1/x**a).limit(...)` will need; with an exception the whole
case split would be lost), it is complete (`is_complete()` is true: the
question is answered), it prints, parses, saves, and certifies like any
answer, and it can never be confused with the unevaluated `limit(...)`
("outcomes stay distinct"). Alternatives considered: the approved
exception (keeps the approved page; loses case splits and costs a
try/except on every call); the set of limit points as a value
(`{-∞, ∞}`, `Interval(-1, 1)`: mathematically clean, but a set where a
number is expected, and harder to compute than a nonexistence proof); a
"does not exist" atom (loses the evidence). The Python class for the value
(`NoLimit` with `.left`, `.right`, `.bounds`, the approved names) is not
built yet: it prints as the call.

`no_limit(...)` has no facts, so arithmetic keeps it as built
(`no_limit(...) + 1` stays a sum), as the unevaluated integral does.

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
3. **Gruntz's algorithm** (`limit/gruntz/`) for exp-log functions at `+∞`:
   one-sided limits at `a` become `x = a ± 1/y`, `-∞` becomes `x = -y`,
   with `y` a fresh positive real symbol; powers whose exponent mentions
   `y` (or is not rational) become `exp(w·log b)`. Then the most rapidly
   varying set Ω (`mrv.rs`), the rewrite in `ω = exp(G) → 0⁺`
   (`rewrite.rs`), and the leading term in `ω` from the series engine with
   `log ω` replaced by its value `G` (so `log ω` is an ordinary coefficient
   and `exp(c·log ω + …)` expands), and the eventual sign (`sign.rs`).
   Details below.
4. **Two sides** (`two_sided` in `limit/mod.rs`): the two-sided expansion
   first; otherwise the one-sided limits. A real variable: equal sides are
   the limit, provably different ones are `no_limit(…,
   one_sided_limits(left, right))`. A complex variable: different real
   sides prove nonexistence; equal ones prove nothing about other
   directions (`log(x)` at `-1` is `iπ` from both real sides and `-iπ`
   from below), so the limit stays unevaluated.
5. **Oscillation**: `sin(u)` or `cos(u)` with a real `u → ±∞` takes every
   value in `[-1, 1]` arbitrarily far out (a continuous `u` passes every
   multiple of `π/2`): `no_limit(…, oscillation_bounds(-1, 1))`. Only the
   whole expression; `x·sin(x)` and `sin(x)/x` (squeeze) are not read yet.

### Gruntz, as built

- **Comparisons with `y`.** `exp(h)` against `y` is decided from the
  expansion of `h` at `+∞`: `h ~ c·y^e·(log y)^k` with `e > 0`, or `e = 0`
  and `k ≥ 2`, is faster than `log y`; `k = 1` is as fast. Comparing through
  `lim h/log y` alone moves `y` up into `exp(y)` and asks the same question
  again (an infinite recursion SymPy avoids by declaring the exponential
  faster without comparing, which is wrong for `exp(√log y)`). Other
  comparisons are `lim log f/log g` by recursion.
- **Rewrite.** The element of Ω containing no other element gives
  `G = ±(its argument)` with `G → -∞`; each element `exp(h)` becomes
  `exp(h - c·G)·ω^c`, `c = lim h/G`, innermost first; the result must not
  contain an element of Ω any more.
- **Guards.** `u ≠ 0` guards (from cancellation at construction) hold near
  `+∞` for an exp-log `u` that is not identically zero (Hardy field), so
  they are accepted; any other guard makes the step undecided.
- **Bounds.** Nesting depth 40, 4,000 limit computations per call, 8 moves
  up, probes up to `t⁶⁴` for a leading term; running out is undecided,
  never an answer. A leading coefficient that is zero in disguise (sign `0`)
  is undecided too.
- **Not yet:** exponents `c` that are not rational (`(3^x + 5^x)^(1/x)`,
  thesis 8.5 and 8.12: the series engine's exponents are rationals), and
  thesis 8.14 (a leading coefficient whose sign Cedar does not read).

## Parameters

When a method needs the sign of a real symbol (by its facts) it stops with
that symbol, and the operation splits: the limit with the symbol replaced by
a fresh positive symbol, by `0`, and by a fresh negative symbol, each put
back, as `Piecewise((L₊, a > 0), (L₀, a = 0), otherwise=L₋)`, nested at most
three deep (deeper: unevaluated). A branch whose input is undefined (`1/a`
at `a = 0`) is left out, and then `a < 0` stays a condition (no otherwise
branch). Complex parameters are not split (the answer would need
`real_part(a)` cases and directed infinities): those limits stay
unevaluated. Signs of constants come from exact values and facts only: a
constant such as `log(2) - 1` whose sign the facts do not give leaves the
step undecided (no numeric evaluation in the algorithm).

## Certification

Claim and certificate kind `limit`, payload `[expression, variable, to,
side, result]`, citing the rule theorems the steps used. The checker
`limit_leading_terms` (`crates/checking/src/checkers/limits.rs`, name
proposed) is registered but minimal: an unevaluated `limit(...)` is
`cedar_proved` (it claims nothing), every decided answer `unsupported`. What
can be checked, and how (the rows other than the first are not built):

| Method | Check | Level |
|---|---|---|
| unevaluated `limit(...)` | claims nothing | trivially `cedar_proved` |
| rational function at a rational point or `±∞` | independent: numerator and denominator as polynomials (`cedar-polynomials`), order of vanishing at the point by repeated exact division by `x - a` (degrees at `±∞`), the quotient of leading coefficients, the sign for infinities and both sides | `cedar_proved` |
| continuity | the value at the point by the checkers' exact evaluator, and the cut guards decided at the point by the jets' cut test (`taylor_at_points` skips points on a cut) | `cedar_proved` for exact values, `numerically_checked` through boxes |
| leading term of an expansion | the recorded `series_expansion` claim (through the leading term) checked by `taylor_coefficients`; reading the limit off a leading term is trivial | as the series claim: Taylor ones today, Laurent and Puiseux `unsupported` until jets carry a valuation |
| Gruntz | each rewrite step (an identity `exp(h) = exp(h - c·G)·ω^c`, checkable at points), each sub-limit `c = lim h/G` (recursively), and each `ω`-series claim (Puiseux in `ω`, coefficients in `y`) | `unsupported` until the series checker handles Puiseux and symbolic coefficients |
| `no_limit` by one-sided limits | the two one-sided claims, each certified as above, and that they differ | as the weaker side |
| `no_limit` by oscillation | the sub-limit `u → ±∞` and continuity on a tail | as the weaker proof |

Evaluating `f` along a sequence approaching the point is evidence, not
proof: at most `numerically_checked`, and never used to decide.

**Lean.** The existing series rules apply to the expansions the limit reads
(`Cedar.Rules.seriesRealPath`, `seriesSlitPlane`, `seriesSplitPositive`,
`seriesSplitNearPositiveAxis`, `seriesPowerAsExponential`; see
[series](series.md#certification)). The limit rules in `lean/Cedar/Rules/` prove the following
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
  `2π⌊x⌋` skips whole periods (see `Cedar/MustFail/Limits.lean`).
- `gruntzRewrite` uses the implementation's `ω = exp(G)` and exponent `c`;
  `gruntzRewriteNeg` uses `ω = exp(−G)` and exponent `−c`. The Hardy-field
  comparability and eventual-nonzero steps (`limitGruntz`,
  `limitEventuallyNonzero`) remain future work.

`crates/checking/src/lean/limits.rs` independently replays finite rational
answers at either real infinity for univariate rational functions with no
extra denominator guards. `limitRational` checks the reversed-polynomial
identities, eventual nonvanishing and the quotient at zero. For example,
`(x+1)/(2x+3)` tends to `1/2`. This does not need the series checker.

## Speed

Instructions per call are small: the sixteen thesis items Cedar decides
take about 20 ms together in a test build (slow-tier test
`limit::gruntz::the_thesis_evaluation_examples`). No workload is unblocked
yet: `sympy-test:series/tests/test_gruntz.py::test_gruntz_evaluation`
needs all nineteen items (8.5, 8.12, 8.14 are not decided), and the other
blocked limit items (`test_issue_10801`, `test_issue_16722`) need
`binomial` and `gamma` asymptotics.

Wall time per item, 2026-12-17, on a loaded machine (not a benchmark: no
instruction counts). Cedar: a release test build, with a fresh workspace
and parsing included. symrs: `gruntz(e, x, oo)` on built expressions, median
of five. symrs agrees with every stated value.

| Thesis item | Cedar | symrs | Cedar is |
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
from the right (`dir="+"`), Cedar's is both sides. `dir="-"` is
`side="left"`, `"+-"` is `"both"`. SymPy returns `AccumBounds(-1, 1)` for
`limit(sin(x), x, oo)` and `oo` for `limit(1/x, x, 0)`; Cedar returns
`no_limit(...)` values with the evidence. `gruntz(e, x, oo)` is
`e.limit(x, to=infinity)`; `limit_seq` is an integer variable.
