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

## Answers that depend on parameters

`integrate` returns a **complete case split** (a piecewise value) when the exceptional
parameter values are finitely many and each case can be integrated: `∫ xⁿ dx` is `log(x)` for
`n = -1` and `x^(n+1)/(n+1)` otherwise.

When that isn't possible, it falls back to the **generic answer with a guard** that states the
missing cases (`x^(n+1)/(n+1)  (n ≠ -1)`), and **the user is told it fell back, and why**.
Never Mathematica's generic answer without a condition.

How the user is told is still open (proposal: the guard always prints with the result, and the
result's description says which cases are missing and why; not a warning, per the project's
errors-not-warnings rule).

## Following the variable's domain (approved 2026-12-17)

Antiderivatives follow the variable's domain; ignoring it is a correctness bug. `∫ 1/x dx` is
`log(|x|)` for a real `x` and `log(x)` for a complex `x` (Cedar's default). Whether formulas
valid only off a branch cut carry a guard is decided once for `derivative` and `integrate`
together (open question).
