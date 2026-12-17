# Series expansions

As built 2026-12-17 in `cedar-calculus` (`crates/calculus/src/series/`) on the
`series` branch. What is approved comes from the symrs design (the
`series_expansion` and `SeriesExpansion` pages, approved 2026-12-09 to 12-12)
and from Cedar's [evaluation and laziness](evaluation-and-laziness.md) and
[derivatives](derivatives.md) pages; everything else here is **proposed**
(see [open questions](open-questions.md#series-expansions-2026-12-17)).

## Operations

| Python | Rust | Status |
|---|---|---|
| `e.series_expansion(x, at=0, up_to=5, side="both")` | `ctx.series_expansion(e, x, SeriesExpansionOptions { at, up_to, side })` | name, `at=`, inclusive `up_to=`, `side=` approved (symrs); keyword-only proposed |
| `s.without_big_o()` | `ctx.without_big_o(s, ..)` | approved |
| `s.big_o()` | `ctx.big_o(s, ..)` | approved as the attribute `.big_o`; a method until the Python class exists |
| `s.up_to()` | `ctx.up_to(s, ..)` | approved as the attribute `.up_to`; a method for now |
| `s.coefficient_of(x**3)` | `ctx.coefficient_of(s, power, ..)` | approved; raising beyond `up_to` was the working assumption, built so |

- **An order is required.** Without `up_to=` the call raises `InvalidArgument`
  naming `up_to`: an expansion with no order is unbounded, and unbounded
  computations raise on evaluation unless given a stop (Cedar, approved
  2026-12-16). This replaces symrs's default `up_to=5`; Cedar's decision is the
  newer one. The lazy infinite series (`up_to=infinity`, `.general_term`) is
  not built.
- **`up_to` is inclusive** and may be rational: `up_to=Rational(9, 5)` keeps
  Puiseux terms through `x^(9/5)`. The remainder is the next exponent on the
  result's grid of `1/q`: `√x + x^(3/2)/2 + O(x²)` for `up_to=3/2` (the `x²`
  coefficient was not computed, so the remainder does not claim it is zero).
- **`side`**: `"both"` (a punctured neighborhood; the real line around the
  point for a real variable), `"right"` (in powers of `x - a`, `x > a`),
  `"left"` (in powers of `a - x`, `x < a`). The left side is written in
  `a - x` so its fractional powers are of a positive number.
- `at=infinity` is built in the engine (`x = 1/t`, `x = -1/t`) but not reachable
  from `series_expansion`: Cedar has no infinite values yet. Parsing reaches
  it (`1 + 1/x + O(1/x², x → ∞)`).

## The value

A series is the expression `truncated_series(x, a, side, start, order, logs,
c₀, c₁, …)` (head name proposed): dense coefficients of `t^start`,
`t^(start + step)`, …, then `O(t^order·|log t|^logs)`, where `t` is `x - a`
(`a - x` on the left), and `step = (order - start)/count`. Dense so the
engine reads it back in one pass; canonical (no leading zeros, the least
denominator), so equal expansions are the same node
(`sin(x)·cos(x)` and `sin(2x)/2` give one node). `big_o()` is the same head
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
  result is undefined exactly where the expansion's form changes.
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

## Branch cuts and branch points

Following the approved branch-cut rule (formulas that hold only off a cut
carry the cut as a guard; [derivatives](derivatives.md#branch-cuts-as-built-2026-12-17)):

- **Off a branch point** (`u → c₀ ≠ 0`), `log u` and `u^p` (`p` not an
  integer) expand around the principal value at `c₀`. No condition when `c₀`
  is positive (value or facts), or when the path is real (one-sided, or a
  real variable) and every coefficient is real (the path stays on the real
  line, where the principal branch is continuous). A number `c₀` on the cut
  otherwise raises `InvalidArgument` naming `side` (no expansion holds on both
  sides of the cut). A symbolic `c₀` gets the guard `¬(c₀ ∈ NonpositiveReals)`:
  `log(a + x)` is `log(a) + x/a + O(x²)  (¬(a ∈ NonpositiveReals))`. The
  inverse functions check their cut expression `w` (`1 - u²`, `1 + u²`,
  `u - 1`) the same way.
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
A Taylor claim's coefficients are compared with the input's Taylor
coefficients at the point, computed by the existing jets of
`taylor_at_points` (independent code: forward-mode arithmetic on numbers).
Parameters are sampled; the variable is set to the point.

| Claim | Level |
|---|---|
| Taylor, no parameters, exact jets (rational functions, algebraic powers at rational points) | `cedar_proved` |
| Taylor, jets through enclosures (`exp(0)`) or with parameters | `numerically_checked` |
| A wrong coefficient | `ClaimRefuted` |
| Laurent, Puiseux, log-series, left side | `unsupported` (proposed: jets with a valuation, `t^m·f(a + t^q)`) |

Cited rule names (to be proved by lane D; none exist yet, so certificates
citing them cannot reach `lean_certified`):

- `Cedar.Rules.seriesRealPath` — on a real path with real coefficients the
  principal `log`/power is continuous along the path, including on the cut;
- `Cedar.Rules.seriesSlitPlane` — `c₀ ∈ slitPlane` gives an analytic branch
  near the point (Mathlib: `Complex.analyticAt_clog`, `analyticAt_cpow`);
- `Cedar.Rules.seriesSplitPositive` — for `t > 0`, `(t^v·W)^p = t^(vp)·W^p`
  and `log(t^v·W) = v·log t + log W` (Mathlib: `Complex.mul_cpow_ofReal_nonneg`,
  `Complex.log_mul_ofReal`);
- `Cedar.Rules.seriesSplitNearPositiveAxis` — `W` analytic, real on the reals,
  `W(0) > 0`: `(t·W)^p = t^p·W^p` and `log(t·W) = log t + log W` for small
  `t ≠ 0`;
- `Cedar.Rules.seriesPowerAsExponential` — `b^w = exp(w·log b)` (the
  definition of `cpow` for `b ≠ 0`).

Beyond these, the series theorems themselves would be needed for
`lean_certified`: the truncated Cauchy product, composition with `exp`,
`log(1 + r)`, `sin`/`cos`, and Miller's power recurrence as statements about
`IsBigO` remainders (`Asymptotics.IsBigO` along `𝓝[≠] a`, `𝓝[>] a`).

## Speed

Instructions for one expansion (`just/measure_series.py`, retired
instructions around the call, median of 3 fresh processes; Cedar through its
Python binding from a **development** build, symrs through its own
interpreter), the expansions of SymPy's `test_rs_series`:

| Workload | Cedar | symrs | Cedar vs symrs |
|---|---:|---:|---|
| `sin(a)*cos(a)`, n=5 | 492,720 | 11,253,825 | 23× faster |
| `(sin(a) - a)*(cos(a**2) + a**4/2)`, n=10 | 960,613 | 27,193,303 | 28× faster |
| `sin(a**2/2 + a/3) + cos(a/5)*sin(a/2)**3`, n=5 | 871,005 | 40,523,545 | 47× faster |
| `sin(x**2 + a)*(cos(x**3 - 1) - a - a**2)`, n=5 | 1,553,144 | 51,581,356 | 33× faster |
| `sin(a**2 - a/3 + 2)**5*exp(a**3 - a/2)`, n=10 | 14,137,289 | 2,695,241,412 | 191× faster |
| `sin(a + b + c)`, n=5 | 826,851 | 21,431,602 | 26× faster |
| `tan(sin(a**2 + 4) + b + c)`, n=6 | 3,069,256 | 84,206,174 | 27× faster |
| `tan(a**(2/5) + a**(2/3) + a)`, n=2 | 2,217,369 | 19,441,106 | 9× faster |
| `exp(x)`, n=30 | 1,032,465 | 69,590,150 | 67× faster |
| `1/sin(x)`, n=12 | 887,772 | 35,718,452 | 40× faster |

Not yet: these as `just bench` workloads with stored expected results.
