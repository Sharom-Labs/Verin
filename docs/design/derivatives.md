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
(proposed).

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
nonzero base alone does not ensure this continuity. The symbolic guards
track definedness, not these local analytic conditions.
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
`log(−1) = +iπ` instead. Even differentiability of the final expression
does not justify that substitution. See
[`derivativePowerAcrossCut`](../../lean/Cedar/MustFail/Derivatives.lean)
and the [local hypotheses](../../lean/Cedar/Rules/Derivatives.lean).
Certificate citations describe the rules used, not a proof that the
hypotheses hold for a particular expression.

Where the derivative does not exist (on the
branch cut of `log` or a non-integer power, at a zero of a root's argument)
nothing is claimed; the formula's value there is the one-sided derivative
every CAS gives (`log(x)′ = 1/x` on the negative reals). The same holds on
every cut of the named functions: the formula's value is the one-sided
derivative from the side the principal value is continuous with (`arcsin`
on real `|u| > 1`, `arcosh` on `u < 1`, `arsinh` and `arctan` on the
imaginary axis beyond `±i`, `arctan2` on `x < 0, y = 0`), since each rule
uses the principal roots of the function's defining formula. This is stated
in the declaration and is an open question below.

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
so those points are skipped, and on a cut the principal roots give the
one-sided derivative the claim states. `arctan2` is undefined for non-real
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
