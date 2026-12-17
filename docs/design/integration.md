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
