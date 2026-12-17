# Derivatives

As built 2026-12-17 in `cedar-calculus`; every name here is **proposed**
(see [open questions](open-questions.md)).

## Operations

| Python | Rust | Meaning |
|---|---|---|
| `e.derivative(x)`, `e.derivative(x, 2)`, `e.derivative(x, order=2)` | `ctx.derivative(e, x, DerivativeOptions { order })` | `∂ⁿe/∂xⁿ`; `order=0` returns `e` |
| `e.derivative(x).derivative(y)` | chained | mixed partials |
| `v.jacobian([x, y])` | `ctx.jacobian(v, &[x, y], JacobianOptions::default())` | for a column or row vector `v` of `m` entries, the `m × n` matrix of `∂v_i/∂x_j` |

`derivative` of an explicit matrix differentiates every entry. The variable
must be a symbol or a call of an undefined function (see below;
`InvalidArgument` otherwise); a part with no rule (a set, a
condition, a function without a derivative rule) raises `InvalidArgument`
naming it. Both operations are eager with a lazy form and cacheable.

## Rules

Sums: one `Add` of the terms' derivatives. Products: the n-ary Leibniz rule,
one `Multiply` per factor that mentions the variable (no pairwise nesting).
Powers `b^w`: `w·b^(w-1)·b′` for `w` without the variable, `b^w·log(b)·w′`
for `b` without it, otherwise `b^w·(w′·log(b) + w·b′·b⁻¹)` (so `x^x` gives
`(log(x) + 1)·x^x`). Quotients are negative powers and `sqrt` is a power.
`exp(u)′ = exp(u)·u′`, `log(u)′ = u⁻¹·u′`, `sin(u)′ = cos(u)·u′`,
`cos(u)′ = -sin(u)·u′`, `tan(u)′ = (1 + tan(u)²)·u′`; `pi` and `E` are
constants, `hold(u)′ = u′`. The named elementary functions:

| Input | Derivative |
|---|---|
| `arcsin(u)` | `(1 - u²)^(-1/2)·u′` |
| `arccos(u)` | `-(1 - u²)^(-1/2)·u′` |
| `arctan(u)` | `(1 + u²)⁻¹·u′` |
| `arctan2(y, x)` | `(x·y′ - y·x′)·(x² + y²)⁻¹` (either argument may be constant) |
| `sinh(u)` | `cosh(u)·u′` |
| `cosh(u)` | `sinh(u)·u′` |
| `tanh(u)` | `(1 - tanh(u)²)·u′` |
| `arsinh(u)` | `(1 + u²)^(-1/2)·u′` |
| `arcosh(u)` | `(u + 1)^(-1/2)·(u - 1)^(-1/2)·u′` |
| `artanh(u)` | `(1 - u²)⁻¹·u′` |

`arcosh` keeps two roots: `(u² - 1)^(-1/2)` has the wrong sign where
`Re u < 0` (at `u = -2` the principal `arcosh` has derivative `-1/√3`).
`sec`, `csc`, `cot`, `sech`, `csch`, and `coth` construct powers and
products of these, so they need no rule. The named functions are
recognized by name once per function met in a call, not per node. [Piecewise
values](piecewise.md#derivatives) differentiate branch by branch, with a boundary caveat
(proposed); a branch's cut guards stay on that branch, like its other
requirements.

The [complex parts](complex-part-rules.md): for `u` real by its facts,
`|u|′ = sign(u)·u′` and `sign(u)′ = 0` (keeping `u`'s definedness). Along
a variable that is real by its facts, `conjugate(u)′ = conjugate(u′)`,
`real_part(u)′ = real_part(u′)`, `imaginary_part(u)′ = imaginary_part(u′)`,
`phase(u)′ = imaginary_part(u′·u⁻¹)`, `|u|′ =
real_part(conjugate(u)·u′)·|u|⁻¹`, and `sign(u)′ = (u′ -
sign(u)·real_part(conjugate(sign u)·u′))·|u|⁻¹`. Along a complex variable
they are not complex-differentiable (unless constant), so `derivative`
raises `InvalidArgument` and suggests declaring the variable real. As for
every rule, nothing is claimed where the derivative does not exist (`|u|`
and `sign(u)` at `u = 0`; there the formula gives `sign(0)·u′ = 0`, the
symmetric derivative).

## Conditions

The chain rules apply where the differentiated subexpressions have the
required derivatives (complex derivatives, or along the reals for a real
variable). At each order the selected branches must be continuous along
the actual path. In particular `b^w` with varying exponent uses the
principal `log b` even though that logarithm is not an input node. A
nonzero base alone does not ensure this continuity, and neither does
differentiability of the final expression.
`Cedar.Rules.derivativePowerSlitPlane` supplies a sufficient checkable
hypothesis for a varying power: the base has positive real part or nonzero
imaginary part at the point. Continuity of the base then keeps it off the
logarithm cut in a neighborhood.

[Off-cut rules](../../lean/Cedar/Rules/CutDerivatives.lean) derive branch
continuity from the argument at the point. For `z = a + ib` the guards are:

| Branch | Open domain for differentiation |
|---|---|
| `log`, principal root, power with noninteger exponent, `phase`, `arctan2(b, a)` | `a > 0` or `b ≠ 0` |
| `arcsin`, `arccos`, `artanh` | `b ≠ 0` or `−1 < a < 1` |
| `arsinh`, `arctan` | `a ≠ 0` or `−1 < b < 1` |
| `arcosh` | `b ≠ 0` or `a > 1` |

The angle rules are for real paths. These guards exclude the singular
endpoints as well as the rays. A path that stays on a cut may still admit
the [path rules](../../lean/Cedar/Rules/InverseDerivatives.lean) if its
branch continuity is proved separately. A fixed nonzero base needs no cut
check when only the exponent varies.

For example, take real `t` and `b(t) = exp(i(t² − π))`. Then `b(0) = −1`
and `b′(0) = 0`. For small nonzero `t`, `log b(t) = i(t² − π)`, so
`b(t)^t` has derivative `−iπ` at zero. The symbolic formula uses
`log(−1) = +iπ` instead. See
[`derivativePowerAcrossCut`](../../lean/Cedar/MustFail/Derivatives.lean)
and the [local hypotheses](../../lean/Cedar/Rules/Derivatives.lean)
(`branch : ContinuousAt (fun t => log (u t)) x` and its analogues).

### Branch cuts (as built 2026-12-17)

So every rule whose formula holds only off a cut carries that condition as
a guard (approved 2026-12-17; see [integration](integration.md)). Each cut
is where one expression `w` of the argument lies on `(-∞, 0]`, and the
guard is `¬(w ∈ NonpositiveReals)`, which is Mathlib's `w ∈ slitPlane`
(`mem_slitPlane_iff_not_le_zero`) and, holding at the point, keeps `w` in
the open slit plane nearby, so the branch is continuous along any path
(`ContinuousAt.clog`):

| Rule | Guard | Lean theorem cited | Its branch hypothesis |
|---|---|---|---|
| `log(u)` | `¬(u ∈ NonpositiveReals)` | `derivativeLog` | `ContinuousAt (log ∘ u)` |
| `u^c`, `c` not an integer by its facts (`sqrt`) | `¬(u ∈ NonpositiveReals)`; `u ≠ 0` on a real path | `derivativeConstantExponent` | `ContinuousAt (log ∘ u)`, `u ≠ 0` |
| `u^v`, both varying | `¬(u ∈ NonpositiveReals)` | `derivativePowerSlitPlane` (guarded or `u` positive); `derivativePower` on a real path | `u x ∈ slitPlane`, exactly the guard; `ContinuousAt (log ∘ u)` |
| `c^v`, constant base | none | `derivativeConstantBase` | none (`c ≠ 0`, stated by `log(c)`) |
| `u^n`, `n` an integer by its facts | none | `derivativeNaturalPower` (`n ≥ 0`); `derivativeConstantExponent` otherwise | none for `n ≥ 0`; see below |
| `arcsin(u)`, `arccos(u)` | `¬(1 - u² ∈ NonpositiveReals)` | `derivativeArcsin`, `derivativeArccos` | `ContinuousAt (arcsin ∘ u)` |
| `artanh(u)` | `¬(1 - u² ∈ NonpositiveReals)` | `derivativeArtanh` | `ContinuousAt (artanh ∘ u)` |
| `arctan(u)`, `arsinh(u)` | `¬(1 + u² ∈ NonpositiveReals)` | `derivativeArctan`, `derivativeArsinh` | `ContinuousAt (f ∘ u)` |
| `arcosh(u)` | `¬(u - 1 ∈ NonpositiveReals)` | `derivativeArcosh` | `ContinuousAt (arcosh ∘ u)` |
| `phase(u)` (real variable) | `¬(u ∈ NonpositiveReals)` | `derivativePhase` | `ContinuousAt (arg ∘ u)` |
| `arctan2(y, x)` | `x > 0 ∨ y ≠ 0` (`mem_slitPlane_iff` for `x + iy`) | `derivativeArctan2` | `ContinuousAt (arg ∘ (x, y))` |
| `exp`, `sin`, `cos`, `tan`, `sinh`, `cosh`, `tanh`, `abs`, `sign`, `conjugate`, `real_part`, `imaginary_part` | none | | none |

Each `w` is exactly the cut: `1 - u² ∈ (-∞, 0]` iff `u` is real with
`|u| ≥ 1`, `1 + u² ∈ (-∞, 0]` iff `u = iy` with `|y| ≥ 1`, `u - 1 ∈ (-∞,
0]` iff `u ≤ 1`, and it is also the cut of the formula's own root, so the
guard implies the formula's nonzero conditions. The guard is dropped:

- when the facts prove `w` positive (`x > 0` for `log(x)`, `x²+1` for
  `arctan(x)` with real `x`), or, for `arctan2`, `x` positive or `y`
  nonzero;
- along a real variable when the argument is real by its facts: the path
  stays on the real line, where each function is continuous wherever its
  formula is defined (the principal value on a cut is the limit from one
  side, and the path cannot leave the cut there without passing a zero of
  a root). `log(x)′ = 1/x` along the reals needs no guard; `x^(3/2)` keeps
  `x ≠ 0`, as `derivativeConstantExponent` requires (the result does not
  state it);
- for `arctan2(y, x)` when `y` does not depend on the variable (the path
  never crosses `y = 0`; on the cut itself the angle is constant), and when
  the rate `x·y′ - y·x′` is zero (`arctan2(x, x)`: the path stays on one
  ray).

`(x**x).derivative(x)` is `(log(x) + 1)·x^x  (¬(x ∈ NonpositiveReals))` for a
complex `x` and `(log(x) + 1)·x^x` for a real or positive one; lane D's
`b(t)^t` gives a guard `¬(exp((t² - π)·ⅈ) ∈ NonpositiveReals)`, which is
`¬(-1 ∈ NonpositiveReals)`, false, at `t = 0`.

Over-strict by design (honest, not wrong): an exponent not an integer by
its facts gets the guard even where its value is an integer (`x^y` at
`y = 2`); `phase(t·z)` keeps the guard though its derivative is `0`. Guards
read the argument's syntax and facts only; there is no deduction at
construction.

**Lean.** The rules' theorems take `ContinuousAt (f ∘ u) x`; the guard
implies it through Mathlib's slit-plane continuity, and a real path implies
it through continuity of the function on the reals. Neither bridge is a
theorem yet, so certificates still cite the theorems above by name, except
the varying power: `derivativePowerSlitPlane` (hypothesis `u x ∈
slitPlane`, exactly the guard) is cited when the guard is attached or the
base is positive. The same form is needed for `log`, constant exponents, the inverse functions,
`phase`, and `arctan2` (`derivative…SlitPlane`), and a real-path form for
each (`u` real near `x`, `u x ≠ 0` or the function's nonzero conditions).
Negative integer exponents cite `derivativeConstantExponent`, whose branch
hypothesis fails on the negative reals for a complex path: they need a
`zpow` theorem without one (`derivativeIntegerPower`).

Where the derivative does not exist and no guard says so (a zero of a
root's argument, `abs` and `sign` at `0`), nothing is claimed.

Definedness is kept as construction keeps it (`x/x` is `1  (x ≠ 0)`):

- the input's guards stay on the result;
- every term of a sum that does not mention the variable is dropped, and
  where it was undefined the input was too, so its requirements become
  guards: `(x + log(y)).derivative(x)` is `1  (y ≠ 0)`, `x + 1/h` gives
  `1  (h ≠ 0)`. Requirements are read off the dropped term's syntax:
  `b ≠ 0` for a power with a negative exponent, `u ≠ 0` for `log(u)`,
  `cos(u) ≠ 0` for `tan(u)`, `1 + u² ≠ 0` for `arctan(u)`, `1 - u² ≠ 0`
  for `artanh(u)`, `cosh(u) ≠ 0` for `tanh(u)`, `x² + y² ≠ 0`, `y ∈ ℝ`,
  and `x ∈ ℝ` for `arctan2(y, x)`, and guards of guarded parts (`arcsin`,
  `arccos`, `sinh`, `cosh`, `arsinh`, and `arcosh` are total); facts that
  prove them omit them (`x + arctan(y)` with real `y` gives `1`);
- a requirement the result states itself is not repeated:
  `(x/h + 1/h).derivative(x)` is `1/h`, not `1/h  (h ≠ 0)`;
- not yet: a power whose exponent's sign is unknown adds nothing (`0^w` is
  defined for some `w`), so such a result can be defined at a few points
  where the input is not.

A Jacobian carries the union of its entries' guards on the matrix.

## Speed

One pass over the input DAG per variable, memoized by handle (the DAG is
hash-consed, so each shared subexpression is differentiated once). Which of
up to 64 variables each node mentions is one bit mask per node, computed
once per call and shared by every column of a Jacobian; the rows of a
Jacobian share one memo per variable. Results are built by ordinary
construction, once per node, so they come out canonical without a second
pass. The requirement walk visits each dropped node once per call.

| Workload | Cedar instructions | symrs | ÷symrs |
|---|---|---|---|
| `GriewankBabyExampleDerivatives.time_jacobian` | 126,516 | 9,156,490 | 0.014 |
| `GriewankLighthouseExampleDerivatives.time_jacobian` | 244,372 | 4,291,321 | 0.057 |
| `TimeLargeExpressionOperations.time_jacobian_wrt_symbols` | 2,766,643 | 41,125,701 | 0.067 |

## Checker: `taylor_at_points`

Finite differences prove nothing, so the checker computes the input's
derivative at sample points by an independent algorithm: forward-mode
truncated Taylor arithmetic (jets of `f(a + t)` to the claimed order) on
the input expression, exactly in complex rationals, with guaranteed boxes
where exact stops (the elementary functions' enclosures). Each operation is
a coefficient recurrence (Cauchy products, `e′ = e·u′` for `exp`,
`u·l′ = u′` for `log`, the coupled `sin`/`cos` pair, `u·p′ = w·p·u′` for
constant powers, `exp(w·log b)` otherwise); nothing is built symbolically,
and products fold pairwise, unlike the n-ary symbolic rule. The inverse
functions and `arctan2` are integrated from their derivatives,
`f_k = (g(u)·u′)_(k-1) / k` with `g` from powers and reciprocals of `u`'s
jet, and only `f_0` from the function's enclosure, so a claimed derivative
of `arcsin(x²)` is checked without evaluating `arcsin`; `g` is undefined
exactly where the function is undefined or not differentiable off its cuts,
so those points are skipped.

**Cuts.** A recurrence gives the one-sided derivative on a cut, but whether
the derivative exists there depends on the whole path, which a truncated
jet cannot see (`log(-2 + i·t⁵)` jumps at `t = 0` although its first
coefficients are real). So where `log`, a power with an exponent not an
integer by its facts (or a varying one), an inverse function, or `phase`
meets its cut value `w ∈ (-∞, 0]` at the point (exactly, or by a box; an
undecided box asks for more precision), its jet is undefined beyond the
value and the point is skipped; for `arctan2`, where `y = 0` and `x ≤ 0`.
The cut does not matter when the argument does not depend on the variable
(read structurally), or along a real variable for an argument real by its
facts: the same conditions under which `derivative` adds no guard, read
from the input, not from the rules. Points on the real line are checked
there, so a wrong value on a real cut (`sign(x)/x` for `log(x)` along a real
`x`) and a cut guard on a real path (too strict) are refuted. `arctan2` is undefined for non-real
arguments. `sinh`, `cosh`, and `tanh` come from `exp(u)` and `exp(-u)`, so
they need no enclosure of their own and confirm the claims' `cosh(x)`
(evaluated through its enclosure) independently. A point where the input's
value is undefined is skipped, whatever its other coefficients. The claimed
result is evaluated at the same point and compared exactly or by disjoint
boxes, so a wrong rule, a missing chain factor, a lost Leibniz term, a wrong
order, or a guard that is too strict (the result undefined where the
derivative exists) raises `ClaimRefuted`. Points where the input is
undefined or not differentiable by these recurrences are skipped. Along a
real variable the complex parts have jets too: `conjugate`, `real_part`,
and `imaginary_part` act on each coefficient, `|u| = (u·conjugate u)^(1/2)`,
`sign u = u·(u·conjugate u)^(-1/2)`, and `phase u = imaginary_part(log u)`;
along a complex variable their jets are unknown and the point is skipped. Level:
`numerically_checked` (sampling); certificate kinds `derivative`
(`[expression, variable, order, result]`) and `jacobian`
(`[matrix, tuple(variables...), result]`).

This is the checker antiderivatives will use: an antiderivative `F` of `f`
is checked by the jet of `F` against `f`, never by the symbolic
`derivative` it would be testing.

## Undefined functions (as built 2026-12-17; names proposed)

`Function("q1")` declares a named undefined function in the workspace;
`q1(t)` is a call kept as is. Details and the reasons for them:

- **A declared function is a symbol in a function space.**
  `Function("q1", arity=1, codomain=Reals)` is the symbol `q1` with domain
  `Functions(Reals, 1)` (`Functions(codomain, arity)`, a set in
  `cedar-sets`; any arity is `tuple()`). So it shares the symbol table and
  everything built on it: identity by name and decorations, `NameConflict`
  against a symbol or a differently declared function of that name, the
  content hash (and so cache keys) covering the declaration, and saving
  with its domain. The registry's built-in tables stay frozen and its
  fingerprint does not change when a function is declared. Rejected: a new
  kernel node kind with its own table (a second symbol table, every crate's
  node matches touched) and registering functions at run time (the
  registry is shared by every workspace and frozen).
- **Calls get the codomain's facts** through the kernel's
  application-facts hook, registered by `cedar-sets` (the one kernel
  change: see [architecture](architecture.md)): `q1(t)` is a finite
  complex scalar by default, real for `codomain=Reals`, so `q1(t) - q1(t)`
  is `0` and products of calls commute. A declared arity is enforced
  (`InvalidArgument`). A declared function is total (as `f : ℂ → ℂ` in
  Lean), so construction may cancel its calls without a guard (theorem
  `Cedar.Rules.applicationDomain`). A plain symbol applied as a head
  (`f(t)` read for an unknown `f` before this change) keeps no facts.
- **Derivatives.** `f(u₁, ..., uₖ)′ = Σ ∂ᵢf(u)·uᵢ′`, where `∂ᵢf` is the
  head `derivative_of(f, i)` (a function registered by `cedar-calculus`,
  `i` counted from 1 as written in `∂₁f`). `q1(t).derivative(t)` is
  `q1′(t)`, higher orders nest (`q1″(t)`), and nested partials are kept in
  one order (inner positions never exceed outer ones), since mixed
  partials commute under the appropriate smoothness hypothesis.
  In [Lean](../../lean/Cedar/Rules/FunctionDerivatives.lean),
  `derivativeApplication` assumes Fréchet differentiability at the tuple
  and a derivative for each argument. `derivativeCoordinate` identifies
  the partial with varying just that coordinate. `derivativeMixed` uses
  C² for two partials and `derivativePartialsPerm` uses Cᵏ to reorder
  k nested partials. Totality alone supplies none of these hypotheses. `∂ᵢf` lies in `f`'s function space with
  codomain `Reals` if `f`'s values are real and `Complexes` otherwise.
- **Differentiating with respect to a call** (`e.derivative(q1(t))`,
  `jacobian(v, [q1(t), ...])`): the call is an independent variable, as if
  replaced by a fresh symbol, differentiated, and put back. Other calls of
  `q1`, and derivatives such as `q1′(t)`, do not depend on it. The variable
  may be any call of a declared function or of a derivative of one
  (`e.derivative(q1′(t))`, for Lagrangians); a function itself (`q1`) is
  not a variable (`InvalidArgument`).
- **Checker.** `taylor_at_points` and every checker that evaluates at
  points sample each declared function as a random polynomial in its
  arguments, fixed for one check (seeded by the check's content, the
  function, and the argument count; degree 3 for up to two arguments,
  less beyond). Real codomains get real coefficients (and a point where
  such a call has non-real arguments says nothing), integer codomains a
  constant, and a value outside the codomain's sign facts makes the point
  say nothing. A derivative head is the polynomial's partial, computed on
  coefficients; jets compose the polynomial with the arguments' jets, and
  a call variable's jet is seeded at its own value. So a missing inner
  factor, a partial taken at the wrong point or along the wrong argument,
  or a call variable that is not independent raises `ClaimRefuted`.

| Workload | Cedar instructions | symrs | Cedar vs symrs |
|---|---|---|---|
| `TimeLargeExpressionOperations.time_jacobian_wrt_functions` | 2,822,164 | 87,594,296 | 31x fewer |
| `TimeLargeExpressionOperations.time_manual_jacobian_wrt_functions` | 7,446,844 | 129,740,899 | 17x fewer |

## Relation to SymPy

`diff(e, x)`, `diff(e, x, n)`, `diff(e, (x, n))`, and `e.diff(x, y)` map to
`derivative` with `order` and chaining; `Matrix.jacobian(X)` maps to
`jacobian(v, [variables])`; `y.diff(Matrix([x1, x2]))` (a gradient column)
is a column built from `derivative` calls. SymPy keeps `Derivative(f(x), x)`
unevaluated for undefined functions and returns no guards; Cedar's
`q1′(t)` is SymPy's `Derivative(q1(t), t)`, and `∂₁f(x, y)` is
`Derivative(f(x, y), x)`. SymPy's `Function('q1')` is `Function("q1")`.
