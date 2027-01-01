# Series expansions

As built 2026-12-17 in `verin-calculus` (`crates/calculus/src/series/`) on the
`series` branch. What is approved comes from the symrs design (the
`series_expansion` and `SeriesExpansion` pages, approved 2026-12-09 to 12-12)
and from Verin's [evaluation and laziness](evaluation-and-laziness.md) and
[derivatives](derivatives.md) pages; everything else here is **proposed**
(see [open questions](open-questions.md#series-expansions-2026-12-17)).

**Result type (approved 2026-12-19):** series results are `SeriesExpansion`, a subclass of `Expression`, so `.big_o` and `.up_to` become attributes and `s + t`, `s * t` are operators on the class. In C the series stays an ordinary expression handle; `verin_coefficient_of` takes the power.

## Operations

| Python | Rust | Status |
|---|---|---|
| `e.series_expansion(x, at=0, up_to=5, side="both")` | `ctx.series_expansion(e, x, SeriesExpansionOptions { at, up_to, side })` | name, `at=`, inclusive `up_to=`, `side=` approved (symrs); keyword-only proposed |
| `s.without_big_o()` | `ctx.without_big_o(s, ..)` | approved |
| `s.big_o` | `ctx.big_o(s, ..)` | approved attribute |
| `s.up_to` | `ctx.up_to(s, ..)` | approved attribute |
| `s.coefficient_of(x**3)` | `ctx.coefficient_of(s, power, ..)` | approved; the monomial is positional or `power=` (approved 2026-12-19); raising beyond `up_to` was the working assumption, built so |

- **An order is required.** Without `up_to=` the call raises `InvalidArgument`
  naming `up_to`: an expansion with no order is unbounded, and unbounded
  computations raise on evaluation unless given a stop (Verin, approved
  2026-12-16). This replaces symrs's default `up_to=5`; Verin's decision is the
  newer one. Explicit `up_to=infinity` returns a deferred series, without
  expanding the source. `coefficient_of` supplies the finite stop, uses the
  ordinary expansion engine and shares a prefix among lookups. Trying to
  force the entire value raises and names `up_to`.
- **`.general_term`** returns the term as an expression in a fresh natural
  summation index (use `free_symbols` to find it); returns `None` when no
  formula is known. Closed forms cover exponential, sine, cosine and the
  reciprocal of a nonvanishing rational affine argument. The finite-prefix
  checker does not certify these closed forms: no evidence is attached.
  Recording a bounded coefficient lookup runs the ordinary finite checker
  path, even if the prefix was already memoized.
- **`up_to` is inclusive** and may be rational: `up_to=Rational(9, 5)` keeps
  Puiseux terms through `x^(9/5)`. The remainder is the next exponent on the
  result's grid of `1/q`: `√x + x^(3/2)/2 + O(x²)` for `up_to=3/2` (the `x²`
  coefficient was not computed, so the remainder does not claim it is zero).
- **`side`**: `"both"` (a punctured neighborhood; the real line around the
  point for a real variable), `"right"` (in powers of `x - a`, `x > a`),
  `"left"` (in powers of `a - x`, `x < a`). The left side is written in
  `a - x` so its fractional powers are of a positive number.
- **`at=infinity`, `at=-infinity`** (built 2026-12-17): the expansion along
  the reals in powers of `t = 1/x` (`-1/x`), `t → 0⁺`, printed with its
  approach: `(x/(x + 1)).series_expansion(x, at=infinity, up_to=2)` is
  `1 - 1/x + 1/x² + O(1/x³, x → ∞)`. `side` must stay `"both"` there (the
  approach has one side); `at=complex_infinity` raises `InvalidArgument` (no
  direction). The stored node still writes the point as side code `±2` with
  `a = 0`. The extracted checker uses the same reciprocal charts.

## The value

A series is the expression `truncated_series(x, a, side, start, order, logs,
c₀, c₁, …)` (head name proposed): dense coefficients of `t^start`,
`t^(start + step)`, …, then `O(t^order·|log t|^logs)`, where `t` is `x - a`
(`a - x` on the left), and `step = (order - start)/count`. Dense so the
engine reads it back in one pass; canonical (no leading zeros, the least
denominator), so equal expansions are the same node
(`sin(x)·cos(x)` and `sin(2x)/2` give one node). `.big_o` is the same head
with no coefficients, printing `O(x⁶)`: a big-O term is a series with nothing
known below its remainder, so no second head is needed.

Rejected: an ordinary sum with an `O(...)` term (as SymPy). Add construction
would combine `O(x³) - O(x³)` to `0`, which is false; making Add absorb terms
needs a hook in the hot path of every sum.

**Printing** (one-line form, approved order: most significant first as the
point is approached): `1 + x + x²/2 + x³/6 + O(x⁴)`,
`ℯ + ℯ·(x - 1) + O((x - 1)²)`, `log(x) + x - x²/2 + O(x³, x → 0⁺)`. The
approach follows the remainder whenever the remainder alone does not place
the expansion: one-sided (`x → 0⁺`, `x → 1⁻`), at `±∞` (`O(1/x², x → ∞)`), a
point that is not a number (`O((x - b)³, x → b)`), or a remainder `O(1)`.
The code and LaTeX forms print the head as a call for now.

**Parsing** reads the printed form back (`Expression.parse(str(s)) == s`, a
tested property over random expansions at several points and sides).
`O(...)` is a remainder only as one whole term of the whole expression (not
inside a call, a product, or parentheses; it raises there) and only when no
function or symbol is named `O`. Without an approach, the remainder must be
`(x - a)^k` (times a power of `log(x - a)`) for one symbol and a number `a`.
The parser hands the terms, the remainder, and the approach to the calculus
area as the internal head `series_from_parts` (name proposed), whose
construction expands the terms through the remainder's order: terms past
the remainder are absorbed (`x + x⁵ + O(x³)` is `x + O(x³)`), so the result
is the same canonical value an expansion gives (`x + O(x³)` parses to the
expansion of `sin(x)` through `x²`). `→` is in the character table.

### Arithmetic

Add or multiply expansions in the same variable, at the same point and on
the same side. Addition stops at the earlier remainder; multiplication
shifts each remainder by the other factor’s leading power (keeping any
logarithmic factors) and takes the earlier bound. Cancellation never erases
a remainder. A product of two purely big-O terms retains their combined
order. In Rust and C the operations are `series_add` and `series_multiply`.

## The engine

- **Coefficients** are exact rationals on a fast path (no workspace work at
  all) and otherwise sparse polynomials over the rationals in their atoms
  (parameters, `√2`, `sin(2)`, `log t`; `series/symbolic.rs`), kept
  expanded and collected, so a coefficient's size is its number of distinct
  monomials, not the history of the arithmetic that made it (with
  construction-built products, the ten coefficients of
  `sin(a² - a/3 + 2)⁵·exp(a³ - a/2)` printed as 43,515 characters; as
  polynomials, 1,491). Expressions are built only to read a coefficient's
  facts or to return it. A symbolic divisor becomes the atom `c⁻¹` built by
  construction, which keeps its definedness (`1/a` carries `a ≠ 0`), so the
  result is undefined exactly where the expansion's form changes. Every
  coefficient divided by, or raised to a power that is not a natural
  number, is recorded (`series/requirements.rs`), and where the terms kept
  don't state it, `u ≠ 0` goes with the result: `1/(a·x + 1)` at `∞` up to
  `0` is `O(1/x)  (a ≠ 0)`. A constant whose real or imaginary part is
  enclosed away from zero (`1 + ⅈ`) needs no condition. If such a
  coefficient varies and can't be shown to stay away from zero, there is no
  expansion; a polynomial in `log t`, `log(log t)`, ..., and their
  reciprocals can.
- **Conditions a term states** are not repeated beside it: `1/(a·x)` is
  undefined for `a = 0`. The operations on stored series (sums, products,
  `big_o`, `coefficient_of`) read them back from the terms before they
  combine, and state what the result no longer does.
- **Natural powers** of a series with symbolic coefficients are computed by
  repeated squaring (no division); Miller's recurrence, which divides by the
  leading coefficient, is kept for rational coefficients and for other
  exponents.
- **Recurrences:** every function is one `O(n²)` pass over coefficients from
  a linear differential equation: Miller's recurrence for powers (integer,
  rational, and symbolic exponents; reciprocals are the power `-1`),
  `e′ = e·w′` for `exp`, `(1 + r)·l′ = r′` for `log`, the coupled pairs for
  `sin`/`cos` and `sinh`/`cosh`; `tan` and `tanh` divide. The inverse
  functions are integrated from their derivatives,
  `f(u) = f(u₀) + ∫ f′(u)·u′ dt`, so their expansions at branch points
  (`arccos(1 - x) = √2·√x + √2·x^(3/2)/12 + …`) come from the power rule.
  Indices count in units of `1/q`, so the recurrences serve Puiseux series
  unchanged.
- **Precision:** each node is asked for a bound its remainder must pass. A
  product first learns its factors' leading exponents and asks each factor
  for the bound less the others' (`sin(x)/x³` gets `sin` three orders
  further); powers and logarithms ask their base for the relative precision
  they need, probing further when every computed coefficient vanishes.
  Precision lost to cancellation is detected at the top, and the whole
  expansion is retried with padding (1, 2, 4, … up to 6 times), else
  `PrecisionNotReached`.
- **Log-series:** `log t` is a coefficient (`x^x = 1 + x·log(x) +
  x²·log(x)²/2 + O(x³·log(x)⁴)`). The remainder's log power and a bound on the
  coefficients' log degree are tracked separately and conservatively.
- **Leading terms for limits** (`series/leading.rs`, added with
  [limits](limits.md)): `leading_term(ctx, e, place)` returns the first
  term `c·t^e` whose coefficient is not zero, with `c` split by powers of
  `log t` (`by_log_power`), the guards the expansion needed, and its
  citations; or `Vanishes` (no nonzero term up to the bound). Since every
  computed coefficient is exact, the first nonzero one is the true leading
  term even when cancellation stops an expansion short; only an expansion
  with no nonzero coefficient through `t⁰` is retried with padding.
  `leading_term_beyond(…, probe, log_value)` serves Gruntz: `probe` keeps
  asking further (up to `t⁶⁴`) for a function that does not vanish but whose
  first terms do, and `log_value` replaces the log basis `log t` by a given
  coefficient. With `log ω = G` known (`ω = exp(G)`), `log ω` is then an
  ordinary coefficient, so `exp(c·log ω + …)` expands instead of failing on
  a log term at `t⁰` (thesis items 8.9, 8.10, 8.20). The expander field is
  `log_value`; the inverse functions' integrals read it too.

## Branch cuts and branch points

Following the approved branch-cut rule (formulas that hold only off a cut
carry the cut as a guard; [derivatives](derivatives.md#branch-cuts-as-built-2026-12-17)):

- **Off a branch point** (`u → c₀ ≠ 0`), `log u` and `u^p` (`p` not an
  integer) expand around the principal value at `c₀`. No condition when `c₀`
  is positive (value or facts), or when the path is real (one-sided, or a
  real variable) and the expression is real on it: by its facts, or because
  the series is exact with real coefficients (the path stays on the real
  line, where the principal branch is continuous). Real coefficients of a
  truncated series are no proof: `-1 - i·t³` starts as `-1`. On a one-sided
  path with `c₀` on the cut, the first coefficient that is not real gives the
  side: above, the principal value; below, `log(c₀) - 2πi` and
  `c₀^p·exp(-2πi·p)`. A number `c₀` on the cut
  otherwise raises `InvalidArgument` naming `side` (no expansion holds on both
  sides of the cut). A symbolic `c₀` gets the guard `¬(c₀ ∈ NonpositiveReals)`:
  `log(a + x)` is `log(a) + x/a + O(x²)  (¬(a ∈ NonpositiveReals))`. The
  inverse functions check their cut expression `w` (`1 - u²`, `1 + u²`,
  `u - 1`) the same way, without choosing a side off the real line.
- **At a branch point** (`u = t^v·W`, `v ≠ 0`): one-sided, `t^v > 0`, so
  `(t^v·W)^p = t^(vp)·W^p` and `log(t^v·W) = v·log t + log W` hold exactly.
  Two-sided they hold near the point only for `v = 1`, integer exponents, and
  `W` real with `W(0) > 0` (then `arg t + arg W` stays in `(-π, π]` for
  small `t`); otherwise the call raises asking for `side=`
  (`sqrt(x² + x³)` is `|x|·…` on the reals: `x + x²/2` on the right,
  `-x - x²/2` on the left).

## Certification

Claim kind and certificate kind `series_expansion`, payload
`[expression, variable, at, up_to, side, result]`; checker
`taylor_coefficients` (`crates/checking/src/checkers/derivatives/series.rs`).
The checker binds the tuple to the payload, checks the local coordinate
and that the stored order exceeds `up_to`, then compares against an
independent sparse jet (`core/jet.rs`, [Stage 6](checker-extraction.md#stage-6-as-built-series-and-limit-jets)). A term is
indexed by a rational valuation, a natural log degree and a monomial in
parameters. Parameters are fixed during the expansion. For example,
`exp(a*x)/x` has a simple pole with coefficient 1 and constant term `a`;
no sampling is needed to check either coefficient.

Each jet has an exclusive precision bound. In a product, a pole of order
`m` consumes `m` powers of the other factor's precision. Cancellation
never creates precision. The checker composes scalar Maclaurin polynomials
by multiplication of jets, independently of the producer's differential
recurrences. It computes **past** the remainder order: a term at that
order is allowed only if its log degree fits the stated log weight.
The extracted path uses leading scalar one for principal splits on positive
paths. On a punctured disk a nontrivial split also requires valuation one
and a real polynomial witness, not just a finite prefix of real coefficients.

| Claim | Level |
|---|---|
| Extracted comparison of Taylor, Laurent, Puiseux or log jets, including one fixed polynomial parameter | `verin_proved` |
| Wider native symbolic agreement or ordinary Taylor fallback, including closed evaluations | at most `numerically_checked` |
| Proven mismatch of a coefficient or log weight | `ClaimRefuted` |
| Unresolved branch, symbolic denominator or insufficient precision without fallback | `unsupported` |

`verin_checking::checkers::derivatives::series::exact_leading` takes the
expression, variable, point, side (−1, 0, 1; 0 at infinity), and optionally
a value for `log t`. It returns a formal leading exponent and terms by log
degree, or `None` (not a proof of zero). A caller must check that a
symbolic leading coefficient is nonzero before using its sign. Substituting
`log_value` only specializes the coefficient polynomial. A Gruntz caller
must prove the substitution and control the remainder when parameters vary;
fixed-parameter estimates alone do not do that.

Lean branch rules:

- `Verin.Rules.seriesRealPath` — on a real path with real coefficients the
  principal `log`/power is continuous along the path, including on the cut;
- `Verin.Rules.seriesSlitPlane` — `c₀ ∈ slitPlane` gives an analytic branch
  near the point (Mathlib: `Complex.analyticAt_clog`, `analyticAt_cpow`);
- `Verin.Rules.seriesSplitPositive` — for `t > 0`, `(t^v·W)^p = t^(vp)·W^p`
  and `log(t^v·W) = v·log t + log W` (Mathlib: `Complex.mul_cpow_ofReal_nonneg`,
  `Complex.log_mul_ofReal`);
- `Verin.Rules.seriesSplitNearPositiveAxis` — `W` analytic, real on the reals,
  `W(0) > 0`: `(t·W)^p = t^p·W^p` and `log(t·W) = log t + log W` for small
  `t ≠ 0`;
- `Verin.Rules.seriesPowerAsExponential` — `b^w = exp(w·log b)` (the
  definition of `cpow` for `b ≠ 0`).

`SeriesRemainders.lean` and `SeriesComposition.lean` have the recurrence of each step of an
expansion, which no step cites yet: `seriesIntegerPowerRecurrence`,
`seriesBranchPowerRecurrence`, `seriesSinhCosh`, `seriesQuotient`, `seriesIntegral` (an
inverse function from its derivative), and `seriesLaurentProduct`. They also have:

- `seriesCompose`: with an outer remainder `O(s^n)`, an inner displacement `O(δ^m)`, and an
  inner remainder `O(δ^N)`, the composition is known to order `min(m·n, N)`. `δ` is any
  quantity tending to zero, so `‖t‖^(1/q)` covers ramified series.
- `seriesReversion`: a candidate inverse `p` with residual `f(p(s)) - (b + s) = O(s^n)` has
  error `O(s^n)`. So substitution is a complete certificate for a reversion.
  `seriesInverseExists` gives the inverse at a simple value.
- `seriesDerivativeRelation` and `seriesRecurrenceUnique`: a relation `q·y' = p` is a
  triangular recurrence, and `q(a) ≠ 0` makes its solution unique.

The recurrences are about analytic jets. An expansion whose coefficients contain `log t`
uses them coefficient by coefficient, and no theorem covers that step.

`lean/Verin/Rules/SeriesValuation.lean` transports `seriesRemainder` and
`seriesAlong` to weighted errors. Replay (`crates/checking/src/lean/series.rs`)
proposes an analytic residual after removing the pole or fractional power.
Lean checks the local identity and nonzero guards, then differentiates on a
neighbourhood to prove vanishing of every required Taylor coefficient.
`seriesLogCompose` also allows the coordinate `t log t` (for `t^t`).
`seriesLeading` converts a strictly higher-order bound into the little-o
premise of `limitLeadingTerm` on a real path. `seriesFinite` handles finite
complex limits without inferring convergence from two rays.

Replay is a subset of exact checking: small jets (at most ten derivatives),
common fractional shifts, supported analytic factors and provable domain
conditions. An unknown leading coefficient cannot be used to direct a
limit. A rejected or unsupported script does not raise evidence. See
`lean/Verin/MustFail/SeriesValuation.lean` for pole, log and parameter
counterexamples.

## Speed

`just bench` workloads `sympy-test:polys/tests/test_ring_series.py::test_rs_series`
(`benchmarks/workloads/sympy-ring-series.json`, programs in
`crates/benchmarks/src/programs/series.rs`): the whole test (its fifteen
expansions, each then cut to its polynomial) and nine single expansions.
Retired instructions of the expansion only, release build, measurement floor
subtracted. Expected results are stored once: the Taylor ones confirmed by
the `taylor_coefficients` checker (slow-tier test
`series::properties::the_benchmark_expansions_are_confirmed_by_the_checker`),
the Puiseux ones checked by the programs against the expansions the SymPy
test states. The symrs references for single expansions
(`just/measure_series.py`, run `symrs-3cf6e06-series-2026-12-17`) are the
cheaper of symrs's `series(e, a, 0, n)` and `rs_series(e, a, n)` (always
`rs_series`); the whole test's references are the slow-corpus run's.

| Workload | Verin | symrs | Verin vs symrs |
|---|---:|---:|---|
| whole test (15 expansions) | 8,239,352 | 1,230,640,737 | 149× faster (SymPy: 4,644× faster) |
| `sin(a)*cos(a)`, n=5 | 65,607 | 1,380,631 | 21× faster |
| `(sin(a) - a)*(cos(a**2) + a**4/2)`, n=10 | 172,463 | 996,777 | 5.8× faster |
| `sin(a**2/2 + a/3) + cos(a/5)*sin(a/2)**3`, n=5 | 188,762 | 926,415 | 4.9× faster |
| `sin(x**2 + a)*(cos(x**3 - 1) - a - a**2)`, n=5 | 239,515 | 1,625,562 | 6.8× faster |
| `sin(a**2 - a/3 + 2)**5*exp(a**3 - a/2)`, n=10 | 4,321,608 | 7,905,425 | 1.8× faster |
| `sin(a + b + c)`, n=5 | 108,895 | 1,084,750 | 10× faster |
| `tan(sin(a**2 + 4) + b + c)`, n=6 | 493,317 | 5,746,673 | 12× faster |
| `tan(a**(2/5) + a**(2/3) + a)`, n=2 | 474,795 | 2,862,342 | 6.0× faster |
| `cos(a**(2/5) + a**(2/3) + a)`, n=2 | 302,316 | 513,266 | 1.7× faster |

The whole test's symrs reference also includes the test's second expansion
of each item by `Expr.series` (much slower than `rs_series`), so its ratio
overstates the per-expansion gap; the single expansions are the fair
comparison.
