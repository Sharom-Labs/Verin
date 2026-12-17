# Integration and the operation framework

Approved decisions, 2026-12-17. Open items are in [open questions](open-questions.md).

## Order

`integrate` is built first, and the shared framework for `simplify`, `solve`, and
`integrate` (methods, steps, evidence) is built through it. `solve` comes second, `simplify`
last.

Why `integrate` first: every antiderivative is certified the same way whatever method found
it (differentiate and compare, through `derivative` and the `taylor_at_points` checker); the
result is one expression plus conditions; the first algorithms (polynomials, rational
functions by Hermite reduction and Lazard–Rioboo–Trager) use machinery Cedar already has.

## When no method succeeds

`integrate` returns the integral **unevaluated**: an integral value that can still be
differentiated (`e.integrate.lazy(x).derivative(x)` gives `e`, as in
[evaluation and laziness](evaluation-and-laziness.md)), evaluated numerically, or retried. It
does not raise.

## Answers that depend on parameters, and partial answers (approved 2026-12-17)

`integrate` returns a **complete case split**: a piecewise value whose branches cover every
input. `∫ xⁿ dx` is `log(x)` for `n = -1` and `x^(n+1)/(n+1)` otherwise.

A case Cedar can't solve is a branch whose value is the **unevaluated integral** itself:

```
∫ xⁿ dx = ⎧ x^(n+1)/(n+1)    if n ≠ −1
          ⎩ ∫ xⁿ dx           if n = −1
```

- Branches are labeled by conditions, never by listed points, so infinite sets are fine
  (`n ∈ ℤ and n ≤ −1`, `x = kπ for some k ∈ ℤ`, sets defined by a property).
- When the unsolved set can't be described, the last branch is **otherwise**: branches are
  tried in order, so the value is always total. The otherwise branch may also cover points
  that are solvable (information lost), never wrong.
- The result stays an `Expression`: it composes, differentiates, evaluates numerically, and
  can be retried. Nothing in it is ever false.
- The user always knows the answer is partial: the unevaluated branch prints with the result,
  and a query (name to approve, e.g. `.is_complete()`) answers it in code.
- No exceptions and no separate result type (both considered and rejected). `solve` and
  `simplify` follow the same pattern (for `solve`: known solutions plus an unevaluated
  remaining part under its condition).
- Never Mathematica's generic answer without a condition.

Piecewise values are part of the bones (they are mentioned by guards in
[construction and conditions](construction-and-conditions.md) but not yet built).

## Following the variable's domain (approved 2026-12-17)

Antiderivatives follow the variable's domain; ignoring it is a correctness bug. `∫ 1/x dx` is
`log(|x|)` for a real `x` and `log(x)` for a complex `x` (Cedar's default). Whether formulas
valid only off a branch cut carry a guard is decided once for `derivative` and `integrate`
together (open question).

## Methods

`method=` follows the project-wide convention approved 2026-12-09 (it says how, never what;
`method="auto"` by default, as in `e.simplify(method="trig")` in
[architecture](architecture.md)). Which method produced a result comes from the existing
recording and `describe()` ([certification](certification.md)); nothing new is needed.

## Branch cuts (approved 2026-12-17)

Formulas that hold only off a branch cut carry that condition as a guard, in `derivative` and
`integrate` alike, because formal certification requires it (Mathlib's
`Complex.hasDerivAt_log` holds only on the slit plane). Facts drop the guard when they prove
it (`x > 0`; real `x` takes `log(|x|)`). `derivative` carries them as built 2026-12-17 (see
[derivatives](derivatives.md#branch-cuts-as-built-2026-12-17)).
