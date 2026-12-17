# Numbers

Approved 2026-12-16.

## Layers

- **Exact:** `Integer`, `Rational`. `exact("0.1")` is 1/10.
- **`Float`:** Cedar's own correctly rounded floating point (MPFR semantics),
  built on the guaranteed layer. The mpmath port in symrs is an algorithm
  reference only.
- **`Approximation`:** a number known to guaranteed digits. `.enclosure` gives
  an interval with exact endpoints that is guaranteed to contain the true
  value. Prose says "guaranteed digits".

The words "certified" and "certificate" are reserved for formal, re-checkable
proofs (Lean). Numeric guarantees use "guaranteed".

## Correct rounding

A correctly rounded result is the exact result rounded once to the target
precision. Results are reproducible bit for bit on every machine, testable
against MPFR, and provable. Transcendental functions are computed as balls,
with precision raised until the whole ball rounds to one value; exact cases
such as `exp(0)` are recognized first.

## Precision and rounding

- `bits=` is accepted everywhere `digits=` is (`Float`, `numeric`,
  `settings`); giving both is an error.
- `settings(rounding=...)` takes `"nearest"` (ties to even, the default),
  `"toward_zero"`, `"toward_positive_infinity"`, or
  `"toward_negative_infinity"`. Rounding affects `Float` arithmetic only;
  an `Approximation` stays guaranteed whatever the mode.
- `PrecisionNotReached` (formerly `NotCertified`) is raised when the requested
  guaranteed digits can't be reached.

## Infinities

`infinity`, `-infinity`, and `complex_infinity` are `InfiniteValue`s, not
`Number`s. `infinity - infinity` and `0 * infinity` raise `Undefined`.

## Large exact values

Exact evaluation stops at 10,000 bits: `factorial(10**6)` stays symbolic, and
construction rules work on the compact form (a ratio of factorials whose
arguments differ by a small integer becomes a short product). `.evaluate()`
computes the full value on request.
