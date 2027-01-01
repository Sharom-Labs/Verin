# Derivatives

As built 2026-12-17 in `verin-calculus`; every name here is **proposed**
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
| `arctan(x=x, y=y)` | `(x·y′ - y·x′)·(x² + y²)⁻¹` (either argument may be constant) |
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
values](piecewise.md#derivatives) differentiate branch by branch, with each branch's cut guards kept on that branch. `derivativePiecewise`
requires the earlier conditions to be defined and false and the selected
condition defined and true throughout a neighborhood, with the selected
value defined there and differentiable at the point.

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

`ParameterIntegrals.lean` has the derivatives of a definite integral, which no rule cites
yet: in one of its bounds (`derivativeIntegralEndpoint`, and for an integrand continuous on
the whole line `derivativeIntegralEndpointContinuous`), in both
(`derivativeIntegralBounds`), and in a parameter of the integrand
(`derivativeIntegralParameter`, `derivativeIntegralSet`, `derivativeIntegralCompact`): one
integrable bound of the derivative near the point is the condition.

## Conditions

The chain rules apply where the differentiated subexpressions have the
required derivatives (complex derivatives, or along the reals for a real
variable). At each order the selected branches must be continuous along
the actual path. In particular `b^w` with varying exponent uses the
principal `log b` even though that logarithm is not an input node. A
nonzero base alone does not ensure this continuity, and neither does
differentiability of the final expression.
`Verin.Rules.derivativePowerSlitPlane` supplies a sufficient checkable
hypothesis for a varying power: the base has positive real part or nonzero
imaginary part at the point. Continuity of the base then keeps it off the
logarithm cut in a neighborhood.

[Off-cut rules](../../lean/Verin/Rules/CutDerivatives.lean) derive branch
continuity from the argument at the point. For `z = a + ib` the guards are:

| Branch | Open domain for differentiation |
|---|---|
| `log`, principal root, power with noninteger exponent, `phase`, `arctan(x=a, y=b)` | `a > 0` or `b ≠ 0` |
| `arcsin`, `arccos`, `artanh` | `b ≠ 0` or `−1 < a < 1` |
| `arsinh`, `arctan` | `a ≠ 0` or `−1 < b < 1` |
| `arcosh` | `b ≠ 0` or `a > 1` |

The angle rules are for real paths. These guards exclude the singular
endpoints as well as the rays. A path that stays on a cut may still admit
the [path rules](../../lean/Verin/Rules/InverseDerivatives.lean) if its
branch continuity is proved separately. A fixed nonzero base needs no cut
check when only the exponent varies.

For example, take real `t` and `b(t) = exp(i(t² − π))`. Then `b(0) = −1`
and `b′(0) = 0`. For small nonzero `t`, `log b(t) = i(t² − π)`, so
`b(t)^t` has derivative `−iπ` at zero. The symbolic formula uses
`log(−1) = +iπ` instead. See
[`derivativePowerAcrossCut`](../../lean/Verin/MustFail/Derivatives.lean)
and the [local hypotheses](../../lean/Verin/Rules/Derivatives.lean)
(`branch : ContinuousAt (fun t => log (u t)) x` and its analogues).

### Branch cuts (as built 2026-12-17)

So every rule whose formula holds only off a cut carries that condition as
a guard (approved 2026-12-17; see [integration](integration.md)). Each cut
is where one expression `w` of the argument lies on `(-∞, 0]`, and the
guard is `¬(w ∈ NonpositiveReals)`, which is Mathlib's `w ∈ slitPlane`
(`mem_slitPlane_iff_not_le_zero`) and, holding at the point, keeps `w` in
the open slit plane nearby, so the branch is continuous along any path
(`ContinuousAt.clog`):

The table gives the cited names in `Verin.Rules`. The middle column applies
both to a recorded guard and to a guard discharged by positivity of `w`.
The last column applies when, instead, the variable and argument are real
by their facts: `u` must stay real **on a neighborhood**, not just have a
real value at the point. For powers this requirement is on the base alone.

| Rule | `w` and theorem off the cut | Real-path alternative and remaining domain |
|---|---|---|
| `log(u)` | `u`: `derivativeLogSlitPlane` | `derivativeLogRealPath`, `u ≠ 0` |
| `sqrt(u)` | `u`: `derivativeSqrtSlitPlane` | `derivativeConstantExponentRealPath`, `u ≠ 0` |
| other `u^c`, `c` not known integral | `u`: `derivativeConstantExponentSlitPlane` | `derivativeConstantExponentRealPath`, `u ≠ 0` |
| `u^v`, both varying | `u`: `derivativePowerSlitPlane` | `derivativePowerRealPath`, `u ≠ 0` |
| `arcsin(u)` | `1 − u²`: `derivativeArcsinOffCut` | `derivativeArcsinRealPath`, `1 − u² ≠ 0` |
| `arccos(u)` | `1 − u²`: `derivativeArccosOffCut` | `derivativeArccosRealPath`, `1 − u² ≠ 0` |
| `artanh(u)` | `1 − u²`: `derivativeArtanhOffCut` | `derivativeArtanhRealPath`, `1 − u² ≠ 0` |
| `arctan(u)` | `1 + u²`: `derivativeArctanOffCut` | same: real arguments are off the cut |
| `arsinh(u)` | `1 + u²`: `derivativeArsinhOffCut` | same: real arguments are off the cut |
| `arcosh(u)` | `u − 1`: `derivativeArcoshOffCut` | `derivativeArcoshRealPath`, `u + 1 ≠ 0` and `u − 1 ≠ 0` |
| `phase(u)` (real parameter) | `u`: `derivativePhaseSlitPlane` | `derivativePhaseRealPath`, `u ≠ 0` |
| `arctan(x=x, y=y)` | `x + iy`: `derivativeArctanXYOffCut` | see below |

[Guard equivalences](../../lean/Verin/Theory/DerivativeGuards.lean) prove
that each `w` gives exactly the open domain above. The [real-path
rules](../../lean/Verin/Rules/PathDerivatives.lean) use continuity of log
from the closed upper half-plane. For `arcosh` the two roots of real
arguments lie in the closed first quadrant, so their product has
nonnegative imaginary part. Remaining nonzero conditions may already be
stated by a reciprocal or a log; `x^(3/2)` on a real path explicitly keeps
`x ≠ 0` because the derivative expression does not state it.

For `arctan(x=x, y=y)` the real paths require `x² + y² ≠ 0`. The ordinary
cut guard is `x > 0 ∨ y ≠ 0`, omitted if the facts prove either side.
`derivativeArctanXYFixedY` applies when `y` is independent of the variable.
`derivativeArctanXYZeroRate` applies when `x·y′ − y·x′` simplifies to zero:
the derivatives and this identity must hold throughout a neighborhood,
not just at one point. Near the negative axis `y/x` then stays constant.

A fixed base uses `derivativeConstantBase` with `c ≠ 0`. Nonnegative
integer literals use `derivativeNaturalPower`; negative ones use
`derivativeIntegerPower` (`u ≠ 0`, no cut). An integer parameter whose
sign is unknown cites both cases. Neither requires continuity of log.

`(x**x).derivative(x)` is `(log(x) + 1)·x^x  (¬(x ∈ NonpositiveReals))` for a
complex `x` and `(log(x) + 1)·x^x` for a real or positive one; the counterexample
`b(t)^t` gives a guard `¬(exp((t² - π)·ⅈ) ∈ NonpositiveReals)`, which is
`¬(-1 ∈ NonpositiveReals)`, false, at `t = 0`.

Over-strict by design (honest, not wrong): an exponent not an integer by
its facts gets the guard even where its value is an integer (`x^y` at
`y = 2`); `phase(t·z)` keeps the guard though its derivative is `0`. Guards
read the argument's syntax and facts only; there is no deduction at
construction.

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
  and `x ∈ ℝ` for `arctan(x=x, y=y)`, and guards of guarded parts (`arcsin`,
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

| Workload | Verin instructions | symrs | ÷symrs |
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
functions and the two-coordinate `arctan` are integrated from their derivatives,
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
value and the point is skipped; for the two-coordinate `arctan`, where `y = 0` and `x ≤ 0`.
The cut does not matter when the argument does not depend on the variable
(read structurally), or along a real variable for an argument real by its
facts: the same conditions under which `derivative` adds no guard, read
from the input, not from the rules. Points on the real line are checked
there, so a wrong value on a real cut (`sign(x)/x` for `log(x)` along a real
`x`) and a cut guard on a real path (too strict) are refuted. the two-coordinate `arctan` is undefined for non-real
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
  `verin-sets`; any arity is `tuple()`). So it shares the symbol table and
  everything built on it: identity by name and decorations, `NameConflict`
  against a symbol or a differently declared function of that name, the
  content hash (and so cache keys) covering the declaration, and saving
  with its domain. The registry's built-in tables stay frozen and its
  fingerprint does not change when a function is declared. Rejected: a new
  kernel node kind with its own table (a second symbol table, every crate's
  node matches touched) and registering functions at run time (the
  registry is shared by every workspace and frozen).
- **Calls get the codomain's facts** through the kernel's
  application-facts hook, registered by `verin-sets` (the one kernel
  change: see [architecture](architecture.md)): `q1(t)` is a finite
  complex scalar by default, real for `codomain=Reals`, so `q1(t) - q1(t)`
  is `0` and products of calls commute. A declared arity is enforced
  (`InvalidArgument`). A declared function is total (as `f : ℂ → ℂ` in
  Lean), so construction may cancel its calls without a guard (theorem
  `Verin.Rules.applicationDomain`). A plain symbol applied as a head
  (`f(t)` read for an unknown `f` before this change) keeps no facts.
- **Derivatives.** `f(u₁, ..., uₖ)′ = Σ ∂ᵢf(u)·uᵢ′`, where `∂ᵢf` is the
  head `derivative_of(f, i)` (a function registered by `verin-calculus`,
  `i` counted from 1 as written in `∂₁f`). `q1(t).derivative(t)` is
  `q1′(t)`, higher orders nest (`q1″(t)`), and nested partials are kept in
  one order (inner positions never exceed outer ones), since mixed
  partials commute under the appropriate smoothness hypothesis.
  The [cited rules](../../lean/Verin/Rules/FunctionDerivatives.lean) are
  conditional: `derivativeApplication` assumes joint Fréchet differentiability
  of the declared function (or derivative head) at the argument tuple over
  the relevant field, and a derivative for each argument. `derivativeCoordinate`
  identifies each partial with varying that coordinate alone. When inserting
  an index reorders k nested partials, `derivativePartialsPerm` assumes Cᵏ
  of the original function there (C² for two). **These are assumptions of
  the certificate, not facts Verin infers from the declaration.** Totality,
  codomain facts and successful Taylor samples do not establish them.
  `∂ᵢf` lies in `f`'s function space with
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

| Workload | Verin instructions | symrs | Verin vs symrs |
|---|---|---|---|
| `TimeLargeExpressionOperations.time_jacobian_wrt_functions` | 2,822,164 | 87,594,296 | 31x fewer |
| `TimeLargeExpressionOperations.time_manual_jacobian_wrt_functions` | 7,446,844 | 129,740,899 | 17x fewer |

## Relation to SymPy

`diff(e, x)`, `diff(e, x, n)`, `diff(e, (x, n))`, and `e.diff(x, y)` map to
`derivative` with `order` and chaining; `Matrix.jacobian(X)` maps to
`jacobian(v, [variables])`; `y.diff(Matrix([x1, x2]))` (a gradient column)
is a column built from `derivative` calls. SymPy keeps `Derivative(f(x), x)`
unevaluated for undefined functions and returns no guards; Verin's
`q1′(t)` is SymPy's `Derivative(q1(t), t)`, and `∂₁f(x, y)` is
`Derivative(f(x, y), x)`. SymPy's `Function('q1')` is `Function("q1")`.
