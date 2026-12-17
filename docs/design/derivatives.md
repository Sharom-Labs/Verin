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
must be a symbol (`InvalidArgument` otherwise); a part with no rule (a set, a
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
recognized by name once per function met in a call, not per node. Cedar
has no piecewise values yet; they need a rule when they land.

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

## Unapplied functions (proposed design, not built)

Cedar has no user-declared functions at run time: the registry is frozen at
startup, so `q1(t)` (PyDy's generalized coordinates, SymPy's
`Function('q1')(t)`) cannot be written. Proposal:

- `Function("q1")` declares a named undefined function in the workspace
  (identity by name and decorations, as symbols; `NameConflict` on a
  clash), with an optional `arity`; calling it gives a `FunctionCall` kept
  as is, with facts from an optional `codomain=` (default `Complexes`).
- The derivative of `f(u₁, ..., uₖ)` is `Σ ∂ᵢf(u) · uᵢ′`, where `∂ᵢf` is the
  `Apply` head `derivative_of(f, i)` (the kernel's non-named heads already
  exist: `NodeView::Apply`, printed `f′` for one argument, `∂₁f` otherwise),
  so `q1(t).derivative(t)` is `q1′(t)` and higher orders stack (`q1″(t)`).
- Differentiating with respect to a call (`e.derivative(q1(t))`, SymPy's
  `diff(expr, q1(t))`, which the `_wrt_functions` workloads need) treats
  the call as an independent variable: the same pass with the call's
  handle as the "symbol".
- The checker samples undefined functions as random polynomials in their
  arguments (fixed per claim), so jets exist for them too.

## Relation to SymPy

`diff(e, x)`, `diff(e, x, n)`, `diff(e, (x, n))`, and `e.diff(x, y)` map to
`derivative` with `order` and chaining; `Matrix.jacobian(X)` maps to
`jacobian(v, [variables])`; `y.diff(Matrix([x1, x2]))` (a gradient column)
is a column built from `derivative` calls. SymPy keeps `Derivative(f(x), x)`
unevaluated for undefined functions (see above) and returns no guards.
