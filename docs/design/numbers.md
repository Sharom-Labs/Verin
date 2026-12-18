# Numbers

Approved 2026-12-16.

## Layers

- **Exact:** `Integer`, `Rational`. `exact("0.1")` is 1/10.
- **`Float`:** Verin's own correctly rounded floating point (MPFR semantics),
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

### Numeric stack as built

- `exact("0.1")` reads signed base-ten integers and fixed-point decimals
  straight into exact rationals. Bare decimals are still not expression
  syntax; a Python `float` is not an exact literal.
- `Float(value, bits=…)` (or `digits=…`) stores a binary dyadic and its
  precision. Explicit `digits` selects $\lceil n\log_2(10)\rceil$ bits.
  Arithmetic on rounded operands uses the active precision and rounding.
  Exact operands are not first rounded
  to that precision. A closed elementary call refines its guaranteed
  enclosure until both endpoints round to the same value, or declines.
- `value.numeric(bits=…)` (or `digits=…`) returns an `Approximation` of
  a closed real value. Its `.enclosure` is a closed `Interval` with exact
  endpoints. For an exact value the endpoints coincide. Otherwise the
  engine requires both endpoints to round to the same requested number of
  significant digits or bits in nearest-even mode, irrespective of the
  caller's rounding setting. Unresolved values (including free symbols and
  undefined functions) fail with `PrecisionNotReached`, not a sample.
- All four entry points share the Rust/Python/C operation table. Neither
  rounded nor guaranteed results are promoted to formal evidence.
  One-line and Python code forms include the precision explicitly.

## Infinities

`infinity`, `-infinity`, and `complex_infinity` are `InfiniteValue`s, not
`Number`s. `infinity - infinity` and `0 * infinity` raise `Undefined`.

### As built (2026-12-17; names marked proposed in open questions)

**Model.** `±∞` are the extended reals' `⊤` and `⊥` (Lean's `EReal`), as
[principles](principles.md) and [expressions and types](expressions-and-types.md)
say. `complex_infinity` is the one point at infinity of the Riemann sphere
(Lean: the `cobounded` filter of `ℂ`). A value at an infinity is the limit
there: `exp(-∞) = 0` because `exp x → 0` as `x → -∞` along the reals. Where
the limit does not exist the value raises `Undefined`; where it exists but is
not one of the three values (`ⅈ·∞`, `log(-∞)`), the expression stays as built.
No rule ever returns a finite value an infinity does not determine.

**Representation.** Three nullary built-ins with fixed identifiers,
registered by `core-functions` like `true` and `false`: `infinity`,
`negative_infinity` (printed `-∞`; one atom, `EReal`'s `⊥`, not the product
`-1·∞`), and `complex_infinity`. Why atoms and not `-1·∞`: the facts of `-∞`
(negative, an extended real) belong on one node; Python classifies a value by
its function alone (`InfiniteValue` costs no extra node read on products);
and every rule recognizes an infinity with one comparison. Why fixed
identifiers: the arithmetic rules recognize them on their cold path without a
registry lookup.

**Facts.** `±∞`: in `ExtendedReals` (not `Reals`, not `Complexes`), positive
or negative, nonzero, scalar. `complex_infinity`: in `ExtendedComplexes`,
nonzero, scalar, no sign. All three carry the kernel fact bit `HAS_INFINITY`,
which propagates to every ancestor like `HAS_PENDING`.

**Finite means proved finite.** `HAS_INFINITY` marks explicit infinities
only: a symbol in `ExtendedReals`, `ExtendedComplexes`, or an interval
closed at `∞`, a call of a function with an extended codomain, and a
quantity with extended values never carry it, yet may be infinite. So no
operation reads "no `HAS_INFINITY`" as "finite". The kernel's one test is
`Facts::is_finite_scalar`: a scalar with no shape, in `ℕ`, `ℤ`, `ℚ`, `ℝ`,
or `ℂ` (finite, as in Lean), with no infinity inside. Construction rules
(their `eligible`) use it, and `Ctx::may_be_infinite(e)` finds a part of
`e` that fails it (an infinity, or a scalar not proved finite), entering
only parts that are not proved finite scalars.

**Zero cost when absent.** The finite-scalar rules (sums, products, powers,
the elementary functions) already skip arguments that are not finite complex
scalars; `HAS_INFINITY` is one of the markers they test. The infinity rules
run only on that skip path, so construction without infinities does the same
work as before (measured: `just bench --compare`, see the hand-in).

**Arithmetic at construction** (`crates/core-functions/src/infinite`; Lean
`Verin.Rules.Infinities`, counterexamples `Verin.MustFail.Infinities`):

| Input | Result | Lean |
|---|---|---|
| `∞ + t`, `-∞ + t`, every other `t` a finite real | `∞`, `-∞` (lost definedness kept as a guard) | `infinityAddReal`, `negativeInfinityAddReal` |
| `∞ + ∞`, `-∞ + -∞` | `∞`, `-∞` | `infinityAddInfinity`, `negativeInfinityAddNegativeInfinity` |
| `complex_infinity + t`, every other `t` finite | `complex_infinity` | `complexInfinityAdd` |
| `∞ + -∞`; `complex_infinity` plus any infinity | `Undefined` | `MustFail.infinityMinusInfinity` |
| `∞ + x` with `x` not proved real (`x + ∞`, `ⅈ + ∞`) | kept, all or nothing (finite terms still collect) | — |
| `c·∞`, `c` a finite real of known sign, or a signed infinity | `∞` or `-∞` by the sign of the product | `infinityMultiplyPositive`, `infinityMultiplyNegative`, `negativeInfinityMultiplyPositive`, `negativeInfinityMultiplyNegative` |
| `c·complex_infinity`, `c` finite nonzero or infinite | `complex_infinity` | `complexInfinityMultiply`, `complexInfinityMultiplyInfinity` |
| `0·∞` (a zero number or a factor proved zero) | `Undefined` | `MustFail.zeroTimesInfinity` |
| `x·∞` with the sign of `x` unknown | kept; known signs absorbed (`-2·x·∞` is `x·(-∞)`) | — |
| `v^0` for an infinite `v` | `1` (the empty product, as `0^0`) | `infinityPowerZero`, `negativeInfinityPowerZero` |
| `∞^a`, `a` a positive real | `∞` | `infinityPower`, `infinityRealPowerPositive` |
| `(-∞)^n`, `n` a positive integer | `∞` (even `n`), `-∞` (odd) | `negativeInfinityEvenPower`, `negativeInfinityOddPower` |
| `complex_infinity^n`, `n` a positive integer | `complex_infinity` | `complexInfinityRealPowerPositive` |
| `v^a`, `v` infinite, `a` a negative real (so `1/∞ = 0`) | `0` | `infinityRealPowerNegative`, `negativeInfinityRealPowerNegative`, `complexInfinityRealPowerNegative` |
| `r^∞`, `r^-∞` for an exact rational `r > 0`, `r ≠ 1` | `∞` or `0` by `r` against 1 | `powerInfinityAboveOne`, `powerInfinityBelowOne`, `powerNegativeInfinityAboveOne`, `powerNegativeInfinityBelowOne` |
| `0^∞` | `0` | `zeroPowerInfinity` |
| `∞^∞`, `∞^-∞` | `∞`, `0` | `infinityPowerInfinity`, `infinityPowerNegativeInfinity` |
| `1^∞`, `1^-∞`, `0^-∞` | `Undefined` | `MustFail.oneToInfinity` |
| anything else (`(-∞)^(1/2)`, `x^∞`, `(-2)^∞`) | kept | — |

*Why all or nothing in sums:* absorbing a real term while keeping `x + ∞`
would make the canonical form depend on the order terms arrive, and the
settled-sum fast path (construction and conditions) must agree with the full
rule. Kept sums stay kept when a finite term is added.

**Elementary functions** (Lean `Verin.Rules.InfiniteFunctions`, limits along
the reals): `exp(∞) = ∞`, `exp(-∞) = 0`, `log(∞) = ∞`, `arctan(±∞) = ±π/2`,
`tanh(±∞) = ±1`, `sinh(±∞) = ±∞`, `cosh(±∞) = ∞`, `|v| = ∞` for every
infinite `v`, `sqrt(∞) = ∞` (a power). `sin`, `cos`, and `tan` at `±∞` or
`complex_infinity`, and `exp(complex_infinity)`, raise `Undefined`
(`MustFail.sineAtInfinity`). Other calls (`log(-∞)`, `arcsin(∞)`,
`real_part(∞)`) stay as built and have no facts.

**Comparisons and sets.** `ExtendedReals` holds `±∞`, `Reals` does not.
`Interval(0, infinity, left_open=True, right_open=True)` has real, positive
members; closed at an infinity, its members are extended reals.

**Elsewhere.** Every operation that uses the laws of a field on parts
treats a part that may be infinite like an infinity: with `x` in
`ExtendedReals`, `x - x` is undefined at `x = ±∞`, not `0`.

- Polynomial algebra (`factor`, `cancel`, `together`, `gcd`, `resultant`,
  Gröbner bases, `degree`) refuses a part that is not a finite scalar
  (`NotPolynomial`: ring laws fail, `∞ - ∞`). `expand` leaves such a value
  as built (`(x + 1)·∞` is `∞` for `-1 < x < 0`, `x·∞ + ∞` is undefined
  there; `(x + 1)² - x²` stays as it is for `x` in `ExtendedReals`).
- `simplify` leaves a part that may be infinite as it is.
- `solve` returns equations with a part that may be infinite unsolved
  (`is_complete` false): `x + 1 = x` holds at `x = ±∞`.
- Linear algebra reads such an entry as no polynomial generator: the
  determinant of `[[x, 1], [x, 1]]` is `x - x` as built, and `inverse`
  refuses (`NotPolynomial`).
- `derivative` refuses (`InvalidArgument`) a value with an infinity or a
  part that may be infinite.
- The derivative of a function with an `ExtendedReals` codomain has an
  `ExtendedReals` codomain, not `Reals`.

Substitution is construction, so `(x**2 + 1).substitute({x: infinity})` is `∞` and
`(x - x**2).substitute({x: infinity})` raises `Undefined`; limits are the
separate operation.

**Printing.** One-line `∞`, `-∞` (a negative term in sums: `x - ∞`),
`complex_infinity`; LaTeX `\infty`, `-\infty`, `\tilde{\infty}`; code form
`infinity`, `-infinity`, `complex_infinity`. Everything printed parses back.

**Python and C.** `verin.infinity` and `verin.complex_infinity`; the class
`InfiniteValue` (a sibling of `Number`). In C, `verin_construct` with the
names `infinity`, `negative_infinity`, `complex_infinity`.

## Large exact values

Exact evaluation stops at 10,000 bits: `factorial(10**6)` stays symbolic, and
construction rules work on the compact form (a ratio of factorials whose
arguments differ by a small integer becomes a short product). `.evaluate()`
computes the full value on request.
