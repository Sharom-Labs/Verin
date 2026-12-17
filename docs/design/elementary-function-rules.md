# Elementary function rules

Scope: `cedar-elementary-functions` (as built 2026-12-17, names pending
approval where marked). `exp`, `log`, `sin`, `cos`, `tan`, `sqrt` and the
constants `pi`, `E`, `I`, over finite complex scalars. Same standard of care
as the [core rules](core-function-rules.md): every rule has a validity
condition, a guard where definedness is lost, and a Lean theorem in
`lean/Cedar/Rules/Elementary.lean`. See also [numbers](numbers.md) and
[principles](principles.md). The complex parts (`abs`, `conjugate`,
`real_part`, `imaginary_part`, `sign`, `phase`) live in the same crate and
have their own page: [complex-part rules](complex-part-rules.md).

## Meaning and definedness

| Cedar | Lean (Mathlib) | Defined |
|---|---|---|
| `exp z` | `Complex.exp z` | everywhere |
| `log z` | `Complex.log z`, principal: `-π < Im(log z) ≤ π`, the negative real axis has argument **+π** | `z ≠ 0` (`logValue`, `LogDefined`) |
| `sin z`, `cos z` | `Complex.sin z`, `Complex.cos z` | everywhere |
| `tan z` | `sin z / cos z` | `cos z ≠ 0` (`tanValue`, `TanDefined`) |
| `sqrt(t)` | `t ^ (1/2 : ℂ)` | as the power |
| `pi` | `(Real.pi : ℂ)` | — |
| `E` | `(Real.exp 1 : ℂ)` | — |
| `I` | `(-1 : ℂ) ^ (1/2 : ℂ)`, equal to `Complex.I` (`imaginaryUnit`) | — |

Mathlib totalizes `log 0 = 0` and `tan` at the poles of `cos` (`tan (π/2) =
0`). Both are junk values, so Cedar does not follow them: `logValue` and
`tanValue` return `none` there, construction of `log(0)` or `tan(π/2)` raises
`Undefined`, and a rewrite that loses `z ≠ 0` adds the guard. A call such as
`log(x)` for unknown `x` is kept with no guard: like `x^-1`, the node itself is
only defined where its argument allows (core's erasure check `D(t)` vetoes
dropping any such call).

**Representations.** `sqrt(t)` constructs `Power(t, 1/2)` (the core rule
table's reading), so `sqrt` never exists as a node and the core power rules
decide everything about roots. `I` constructs `(-1)^(1/2)`, the same value the
checking crate already uses for `i`, so core arithmetic gives `I·I = -1` with
no extra rule, and the core rule for rational powers of -1 gives `I³ = -I`
and `I⁴ = 1` (see [core rules](core-function-rules.md), "Powers of -1"). `pi` and `E` are nullary functions (named functions have
identity by name), recognized by the rules as undecorated `pi`/`E` calls.

*Why `I` is a power and not an atom:* an atom would need its own rules in
`Multiply` (`I² = -1`) and in the exact checker; the power is already handled
everywhere. *Why `E` is an atom and `exp(1)` constructs it:* `log(E) = 1` and
the printed `ℯ` follow at once, as in SymPy and Mathematica; `E^x` and
`exp(x)` stay two spellings (a later rule may join them).

`—` means no additional guard. `N(x)` is `x ≠ 0` via `Construction::require`,
omitted when the facts prove it and `Undefined` when they refute it.

## exp

| Input → result | Required evidence | Extra guard | Lean certificate steps |
|---|---|---|---|
| `exp(0) → 1` | Argument proved zero | — | `Cedar.Rules.expZero` |
| `exp(1) → E` | Exact one | — | `Cedar.Rules.expOne` |
| `exp(log x) → x` | Any `x` (log already excludes zero) | `N(x)` | `Cedar.Rules.expLog`, `Cedar.Rules.logDomain` |
| `exp(z + 2πik) → exp(z)` | Exact rational multiples of `πi` reduced into `(-1, 1]`; symbolic terms `c·n·π·i` with `c` an even integer and all other factors integral by facts | — | `Cedar.Rules.expPeriodic` (`Cedar.Rules.integerMultiply` for symbolic `n`) |
| `exp(z + πi) → -exp(z)` | Remaining multiple exactly 1, `z` not empty | — | `Cedar.Rules.expAntiperiodic` |
| `exp(qπi) → (-1)^q` | Pure exact rational multiple `q` (after the period reduction); power construction reduces `(-1)^q` to `±(-1)^f`, so `exp(πi/2) → I`, `exp(-πi/2) → -I`, `exp(πi/3) → (-1)^(1/3)`, `exp(πi) → -1` | — | `Cedar.Rules.expMinusOnePower` |
| Otherwise keep | | — | `Cedar.Rules.keep` |

## log

| Input → result | Required evidence | Extra guard | Lean certificate steps |
|---|---|---|---|
| `log(0) → Undefined` | Argument proved zero | Failed `N(0)` | `Cedar.Rules.rejectLogZero` |
| `log(1) → 0` | Exact one | — | `Cedar.Rules.logOne` |
| `log(-1) → π·I` | Exact minus one (argument +π) | — | `Cedar.Rules.logMinusOne` |
| `log(E) → 1` | The constant `E` | — | `Cedar.Rules.logE` |
| `log((-1)^f) → fπi` | Rational `-1 < f ≤ 1` (canonical `0 < f < 1`); so `log(I) → πi/2` | — | `Cedar.Rules.logMinusOnePower` |
| `log(-(-1)^f) → (f-1)πi` | Rational `0 < f ≤ 2`; so `log(-I) → -πi/2` | — | `Cedar.Rules.logNegatedMinusOnePower` |
| `log(exp z) → z` | `z` real by facts | — | `Cedar.Rules.logExpReal` |
| `log(exp(r + qπi)) → r + qπi` | Every other term real by facts, `-1 < q ≤ 1` exact rational | — | `Cedar.Rules.logExpShift`, `Cedar.Rules.realAdd` |
| Otherwise keep (also `log(exp z)` for complex `z`) | | — | `Cedar.Rules.keep` |

`log(exp z) = z` holds exactly when `-π < Im z ≤ π`; facts can prove that only
through reality, or through an explicit rational multiple of `πi` (which
`exp` has already reduced into the principal strip, so `log(exp(r + 3πi/2))`
gives `r - πi/2`).

## sin, cos, tan

| Input → result | Required evidence | Extra guard | Lean certificate steps |
|---|---|---|---|
| `sin(0) → 0`, `cos(0) → 1`, `tan(0) → 0` | Argument proved zero | — | `Cedar.Rules.sinZero`, `Cedar.Rules.cosZero`, `Cedar.Rules.tanZero` |
| `f(z + 2πk) → f(z)` (`tan`: `πk`) | Exact rational multiples of `π` reduced into `(-1, 1]` (`tan`: `(-1/2, 1/2]`); symbolic `c·n·π` with `c` a multiple of the period and integral factors | — | `Cedar.Rules.sinPeriodic`, `Cedar.Rules.cosPeriodic`, `Cedar.Rules.tanPeriodic` (`Cedar.Rules.integerMultiply`) |
| `sin(z + π) → -sin z`, `cos(z + π) → -cos z` | Remaining multiple exactly 1, other terms present | — | `Cedar.Rules.sinAntiperiodic`, `Cedar.Rules.cosAntiperiodic` |
| `f(-a) → ±f(a)` (odd `sin`, `tan`; even `cos`) | `a` a negative number, a product with a negative rational coefficient, or a negative multiple of `π` | — | `Cedar.Rules.sinNegate`, `Cedar.Rules.cosNegate`, `Cedar.Rules.tanNegate` |
| `f(qπ)` for `q` in `{0, 1/6, 1/4, 1/3, 1/2}` → table value | After reduction; `sin`/`cos` reach `(1/2, 1]` through the supplement | — | `Cedar.Rules.sinPiDivSix`, `Cedar.Rules.sinPiDivFour`, `Cedar.Rules.sinPiDivThree`, `Cedar.Rules.sinPiDivTwo`, `Cedar.Rules.cosPiDivSix`, `Cedar.Rules.cosPiDivFour`, `Cedar.Rules.cosPiDivThree`, `Cedar.Rules.cosPiDivTwo`, `Cedar.Rules.tanPiDivSix`, `Cedar.Rules.tanPiDivFour`, `Cedar.Rules.tanPiDivThree`, `Cedar.Rules.sinSupplement`, `Cedar.Rules.cosSupplement`, `Cedar.Rules.squareRootReal` |
| `tan(π/2 + kπ) → Undefined` | After reduction, exactly `1/2` | Raises (cos is zero) | `Cedar.Rules.tanPole` |
| Otherwise keep (an unlisted reduced angle such as `sin(2π/5)` stays) | | — | `Cedar.Rules.keep` |

Table values: `sin(π/6) = 1/2`, `sin(π/4) = (1/2)·√2`, `sin(π/3) = (1/2)·√3`,
`tan(π/6) = (1/3)·√3`, `tan(π/3) = √3`, with `√n` the power `n^(1/2)` and the
rational coefficient kept separate as in the core table. Parity is not tried
on sums (`sin(-x - y)` stays): choosing a canonical sign for a sum needs a
tie-break that later work may add.

## Facts on kept calls

Sufficient conditions on finite scalar arguments; no facts rule adds guards.
Markers (pattern, pending, hold) propagate as in the core table.

| Fact | Sufficient condition | Lean certificate steps |
|---|---|---|
| `exp z` nonzero | Always | `Cedar.Rules.expNonzero` |
| `exp z` positive real | `z` real | `Cedar.Rules.expPositive` |
| `sin z`, `cos z`, `tan z` real | `z` real (`tan`: where defined) | `Cedar.Rules.sinReal`, `Cedar.Rules.cosReal`, `Cedar.Rules.tanReal` |
| `log z` real | `z` positive real | `Cedar.Rules.logReal` |
| `log z` positive / negative | `z` an exact rational above / below one | `Cedar.Rules.logPositive`, `Cedar.Rules.logNegative` |
| `pi`, `E` positive real | Always | `Cedar.Rules.piPositive`, `Cedar.Rules.eulerPositive` |

Facts cannot express `-1 ≤ sin x ≤ 1`; nothing is claimed about it.

## Counterexamples

`lean/Cedar/MustFail/Elementary.lean` proves that these tempting rules are
false, so the table above must never contain them: `log(xy) = log x + log y`
even for nonzero `x, y` (`logProduct`, at `x = y = -1`); `log(exp z) = z` for
all `z` (`logExpUnrestricted`, at `2πi`); `log(x²) = 2 log x`
(`logSquare`); `exp(log x) = x` without the guard (`expLogUnguarded`, Mathlib's
`log 0 = 0`); `tan(π/2) = 0` (`tanPoleNotZero`); `exp z` positive or `sin z`
real for complex `z` (`expNotAlwaysPositive`, `sinNotAlwaysReal`); `log`
real on negative reals (`logNegativeNotReal`); `log((-1)^f) = fπi` outside
`(-1, 1]` (`logMinusOnePowerOutside`, at `f = 3/2`). The negative-base
counterexamples of the power rules live here too because they use `I`:
`negativeBaseNotNegated`, `negativeBaseNeedsSign`, `negativeProductSplit`,
`minusOneTowerLowerEndpoint`.

## Enclosures (as built 2026-12-17)

Each function and constant except `sqrt` (which constructs a power) has the
per-function property `"enclosure"` (name pending approval), a
`PropertyValue::Native` hook: precision in bits and one complex box per
argument in, one complex box out, every value at every point of the boxes
inside. Boxes travel as eight integers (midpoint and radius of the real and
imaginary balls as mantissa and exponent), so no workspace node is made. The
hook raises `Undefined` when undefined at every point (`log` of an exact
zero) and `PrecisionNotReached` when a box touches a pole or crosses the cut
of `log`. The checking crate reaches it through the registry, never a
compile dependency, and checks these rules' recorded steps with it (see
[certification](certification.md), "As built"). `I` constructs `(-1)^(1/2)`
and never exists as a node; its enclosure (the exact box `0 + 1i`) lets the
checker confirm the `imaginaryUnit` step.

Algorithms (rigorous; see `docs/measurements/2026-12-17-enclosure-speed.md`):
each series is evaluated at the midpoint in fixed point (integers at a
working scale `w`, every operation truncating once, so within one unit of
`2^-w`), with the error counted in units next to each loop and turned into a
ball only at the end. The argument's radius enters through a derivative bound:
`exp(m)(r + r²)` for `exp` (`r ≤ 1/2`; wider balls take both ends), `r/(m - r)`
for `log`, `r` for `sin`, `cos`, `atan`. `π`, `log 2`, and `atan(j/8)`
(`j = 1..7`) are computed once per process at the highest scale asked for so
far (at least 128 bits) and reused by truncation (within 3 units).

| Function | Reduction | Series and tail bound |
|---|---|---|
| `exp x` (real) | `x = k log 2 + t`, `|t| < 1/2`; `t/2^s`, `s ≈ √w/2`, then `s` squarings (relative error doubles plus 2 units each); exact `2^k` | Taylor; `2|u|^(N+1)/(N+1)!` for `|u| ≤ 1/2` |
| `log x` (real, `x > 0`) | `x = 2^k y`, `y ∈ [3/4, 3/2)`; `k log 2` from the cache | `2 atanh z`, `z = (y-1)/(y+1)`, `|z| ≤ 1/5`; tail `< 2|z|^(2n+1)` |
| `sin x`, `cos x` (real) | `x = nπ/2 + t`, `|t| < 1`, at `w + size + 3` bits, then truncated | one series of `t^k/k!` for both; Lagrange `|t|^K/K!`, then the quadrant |
| `atan t` (for `arg`) | `atan t = π/2 - atan(1/t)` for `|t| > 1`; `atan x = atan(j/8) + atan v`, `j/8` nearest, `|v| ≤ 1/16` | alternating series; tail below the first omitted term |
| `π` | Machin: `16 atan(1/5) - 4 atan(1/239)` | alternating; tail `< k^-(2n+1)` |
| `log 2` | `2 atanh(1/3)` | tail `< 3^-(2n+1)` |
| `atan(j/8)` | Euler's series at `j/8` (`j ≤ 3`) or `π/4 - atan((8-j)/(8+j))` | positive terms shrinking by `y = x²/(1+x²) ≤ 1/2`; tail `≤ 2y^n` |
| complex | `exp(a+bi) = e^a(cos b + i sin b)`; `sin`, `cos` through `cosh`, `sinh` (`e^-b = 1/e^b`); `tan = sin/cos`; `log z = log|z| + i arg z`, `arg` by quadrant from `atan`, continuous up to the cut from above; combined with ball operations | |

Accuracy: at precision `p` real results are within about `2^-(p+15)` (relative
for `exp`; absolute otherwise, with extra working bits near `log 1`, `sin 0`,
`atan 0`), complex ones about `2^-p` (tests check width below `2^-(p-8)`
against stored 60-digit mpmath references for `exp(1)`, `exp(-30)`, `sin(1)`,
`cos(1)`, `tan(1)`, `log 2`, `log 10`, `sin(100)`, `exp(i)`, `sin(i)`,
`cos(i)`, `log(-1)`, `log(±i)`, `log(-1+i)`, `π`, `E`; slow sweeps check
random boxes against the previous ball-arithmetic code kept in the tests as
an independent reference). Inputs with a radius widen the result
accordingly. `|x| ≥ 2^62` is refused (`PrecisionNotReached`). Cost in a test
build is about 5 to 10 µs per real call at 64 bits (15 to 25 µs complex); the
latest `(sin z, cos z)` pair is reused per thread.

## Printing and parsing

`E` prints `ℯ` (U+212F) and `(-1)^(1/2)` prints `ⅈ` (U+2148) in the one-line
form; the parser reads both back (character-table entries naming `E` and
`I`), and also the names `pi`, `E`, `I`, so `3 + 4*I` is exact. Plain `e` and
`i` stay ordinary symbols. `π` was already the Greek letter of `pi`; `√x` is
the core power. Code form keeps `E`, `pi`, and `(-1)**Rational(1, 2)`.

## Pending approval

- Glyphs `ℯ` and `ⅈ` (rather than plain `e`, `i`, which would clash with
  symbols of those names).
- The property name `"enclosure"` and its eight-integer box convention.
- `I` constructing `(-1)^(1/2)`; `exp(1)` constructing `E`.
