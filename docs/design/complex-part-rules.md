# Complex-part rules

Scope: `verin-elementary-functions` (`src/complex_parts/`, as built
2026-12-17; every name except `magnitude`/`abs` is pending approval, see
[open questions](open-questions.md)). The magnitude `abs`, `conjugate`,
`real_part`, `imaginary_part`, `sign`, and `phase` over finite complex
scalars. Same standard of care as the [core](core-function-rules.md) and
[elementary](elementary-function-rules.md) rules: every rule cites a Lean
theorem in `lean/Verin/Rules/ComplexParts.lean`, and the wrong versions are
refuted in `lean/Verin/MustFail/ComplexParts.lean`.

Use Python's built-in `abs(z)` or `z.magnitude()` for the approved magnitude
operation; there is no separate `verin.abs` export.

## Meaning and definedness

| Verin | Lean (Mathlib) | Defined |
|---|---|---|
| `abs z` (`|z|`, the built-in `Magnitude`) | `(‖z‖ : ℂ)` (`absValue`) | everywhere |
| `conjugate z` | `starRingEnd ℂ z` | everywhere |
| `real_part z`, `imaginary_part z` | `(z.re : ℂ)`, `(z.im : ℂ)` | everywhere |
| `sign z` | `z / ‖z‖`, and `0` at `0` (`signValue`) | everywhere |
| `phase z` | `Complex.arg z`, in `(-π, π]` (`phaseValue`) | `z ≠ 0` |

`sign 0 = 0` is a value, not a junk value: it is the standard convention
(SymPy, Mathematica, `numpy.sign`) and keeps `z = |z|·sign z` true
everywhere. Mathlib's `arg 0 = 0` *is* a junk value, so `phase(0)` raises
`Undefined` (theorem `phaseDomain`), and a rule that drops a `phase` call
keeps `u ≠ 0`.

Dropping a subtree uses the core definedness obligation `D(t)`: `real_part`
of a real `t` is `t`, but `imaginary_part(1/x)` → `0` keeps `x ≠ 0`. The walk
is bounded and conservative (an unknown function vetoes the rule).

## Rules

| Input | Result | Theorem |
|---|---|---|
| `abs t`, `t` real and ≥ 0 | `t` | `absNonnegative` |
| `abs t`, `t` real and ≤ 0 | `-t` | `absNonpositive` |
| `abs(a + bⅈ)`, rational `a`, `b` | `(a² + b²)^(1/2)` | `absGaussian` |
| `abs(x·y·…)` | `|x|·|y|·…` | `absMultiply` |
| `abs(b^w)`, `w` real | `|b|^w` | `absRealPower` |
| `abs(exp z)` | `exp(real_part z)` | `absExp` |
| `abs(-s)` for a sum `s` | `abs s` (one sign chosen) | `absNegate` |
| `abs(conjugate z)` | `abs z` | `absConjugate` |
| `abs(sign z)`, `z ≠ 0` by facts | `1` | `absSignNonzero` |
| `conjugate t`, `t` real | `t` | `conjugateReal` |
| `conjugate(a + bⅈ)` | `a - bⅈ` | `conjugateGaussian` |
| `conjugate` of `+`, `·`, `exp`, `sin`, `cos`, `tan` | pushed inside | `conjugateAdd`, `…Multiply`, `…Exp`, `…Sin`, `…Cos`, `…Tan` |
| `conjugate(b^n)`, integer `n` | `conjugate(b)^n` | `conjugateIntegerPower` |
| `conjugate((-1)^w)`, `w` real | `(-1)^(-w)` | `conjugateMinusOnePower` |
| `conjugate(conjugate z)` | `z` | `conjugateInvolutive` |
| `real_part t`, `imaginary_part t`, `t` real | `t`, `0` | `realPartReal`, `imaginaryPartReal` |
| Gaussian rationals | `a`, `b` | `realPartGaussian`, `imaginaryPartGaussian` |
| `real_part`, `imaginary_part` of a sum | the sum of the parts | `realPartAdd`, `imaginaryPartAdd` |
| real factors of a product | pulled out | `realPartRealFactor`, `imaginaryPartRealFactor` |
| a factor `ⅈ` | `real_part(ⅈw) = -imaginary_part w`, `imaginary_part(ⅈw) = real_part w` | `realPartImaginaryFactor`, `imaginaryPartImaginaryFactor` |
| of `conjugate z` | `real_part z`, `-imaginary_part z` | `realPartConjugate`, `imaginaryPartConjugate` |
| `sign t`, `t` > 0, < 0, = 0 | `1`, `-1`, `0` | `signPositive`, `signNegative`, `signZero` |
| `sign(a + bⅈ)` | `(a + bⅈ)·(a² + b²)^(-1/2)` | `signGaussian` |
| `sign(x·y·…)` | `sign x · sign y · …` | `signMultiply` |
| `sign((-1)^w)`, `w` real | `(-1)^w` | `signMinusOnePower` |
| `sign(-s)` for a sum `s` | `-sign s` | `signNegate` |
| `sign(sign z)` | `sign z` | `signIdempotent` |
| `phase t`, `t` > 0 or < 0 | `0` or `π` | `phasePositive`, `phaseNegative` |
| `phase((-1)^f)`, `0 < f < 1` | `f·π` | `phaseMinusOnePower` |
| `phase(c·(-1)^f)`, `c < 0` | `(f - 1)·π` | `phaseNegatedMinusOnePower` |
| `phase(a + bⅈ)`, rational `a`, `b ≠ 0` | `arctan(x=a, y=b)` (which folds: `phase(1 + ⅈ) = π/4`, `phase(3 + 4ⅈ) = arctan(x=3, y=4)`) | `phaseGaussian` |
| `phase(p·z)`, `p` > 0 | `phase z` | `phasePositiveFactor` |

**Canonical sign of a sum.** `|t - s|` and `|s - t|` must be one node, so
`abs` and `sign` choose a representative of `±s`: the leading term is the
term whose non-numeric factors come first in canonical order, and its
coefficient is made positive. `|t - s|` therefore prints `|s - t|`. The
choice is a total order on terms, so it is unique.

**Real and imaginary parts distribute over sums** (decided): `real_part(x +
ⅈy)` with real `x`, `y` becomes `x`, and the rectangular identity `z =
real_part z + ⅈ·imaginary_part z` reduces by construction for any `z` whose
real and imaginary terms are visible. The cost is a larger result for a long
complex sum; the benefit is that the parts of sums never need a separate
normal form. A product of two non-real factors is kept (`real_part(xy) ≠
real_part(x)·real_part(y)`, counterexample `realPartNotMultiplicative`).

**Not rewritten.** `conjugate(log z)` and `conjugate(z^(1/2))` (they fail on
the negative real axis: `conjugateLogOnCut`, `conjugatePowerOnCut`),
`abs(x^w)` for complex `w` (`absComplexPower`), `|x|²` versus `x²` for real
`x` (two distinct nodes; a power rule could join them).

## Facts

`abs z` is real and nonnegative, positive when `z ≠ 0`. `conjugate z` is
nonzero when `z` is. `real_part`, `imaginary_part`, and `phase` are real.
`sign t` of a real `t` is an integer with `t`'s sign facts; otherwise `sign
z` is nonzero when `z` is. Lean: `absNonnegativeFact`, `absNonzero`,
`conjugateNonzero`, `realPartIsReal`, `imaginaryPartIsReal`, `phaseIsReal`,
`signRealInteger`, `signRealSign`, `signNonzero`.

## Counterexamples (`MustFail`)

`absNotIdentity` (`|-1| ≠ -1`), `absNotAdditive`, `absSquareNotSquare`
(`|ⅈ|² ≠ ⅈ²`), `absComplexPower` (`|(-1)^ⅈ| = e^(-π) ≠ 1`),
`conjugateNotIdentity`, `conjugateLogOnCut`, `conjugatePowerOnCut`,
`realPartNotMultiplicative`, `phaseNotAdditive`, `signNotAdditive`,
`phaseNotTotal`.

## Enclosures

Hooks on the `"enclosure"` property: `abs` is `sqrt(re² + im²)` clamped to
`[0, ∞)`; `conjugate`, `real_part`, and `imaginary_part` are exact on boxes;
`sign` is `z / |z|`, exact `0` at an exact zero, and `PrecisionNotReached`
when the box contains zero but is not zero; `phase` is the imaginary part of
the `log` enclosure.

## Derivatives

See [derivatives](derivatives.md): `|u|′ = sign(u)·u′` and `sign(u)′ = 0`
for real `u`; along a real variable the others are differentiated
componentwise. Along a complex variable these functions are not
complex-differentiable and `derivative` raises `InvalidArgument`.

## Printing and parsing

`abs z` prints `|z|` (LaTeX `\left|z\right|`) and parses back from `|z|`.
The others print by name in the one-line form (`conjugate(z)`,
`real_part(z)`), as `\overline{z}`, `\operatorname{Re}`, `\operatorname{Im}`,
`\operatorname{sgn}`, `\arg` in LaTeX, and as methods in the code form
(`z.conjugate()`, `abs(z)`). Python's `abs(e)` is `e.magnitude()`.
