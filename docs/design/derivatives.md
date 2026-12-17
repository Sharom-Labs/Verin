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
constants, `hold(u)′ = u′`.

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
symmetric derivative). Cedar has no piecewise values, inverse trigonometric
or hyperbolic functions yet; each needs a rule when it lands.

## Conditions

The claim: wherever the input is differentiable `order` times in the
variable (complex-differentiable; along the reals for a real variable), the
result equals that derivative. Where the derivative does not exist (on the
branch cut of `log` or a non-integer power, at a zero of a root's argument)
nothing is claimed; the formula's value there is the one-sided derivative
every CAS gives (`log(x)′ = 1/x` on the negative reals). This is stated in
the declaration and is an open question below.

Definedness is kept as construction keeps it (`x/x` is `1  (x ≠ 0)`):

- the input's guards stay on the result;
- every term of a sum that does not mention the variable is dropped, and
  where it was undefined the input was too, so its requirements become
  guards: `(x + log(y)).derivative(x)` is `1  (y ≠ 0)`, `x + 1/h` gives
  `1  (h ≠ 0)`. Requirements are read off the dropped term's syntax:
  `b ≠ 0` for a power with a negative exponent, `u ≠ 0` for `log(u)`,
  `cos(u) ≠ 0` for `tan(u)`, and guards of guarded parts; facts that prove
  them omit them;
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
and products fold pairwise, unlike the n-ary symbolic rule. The claimed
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
