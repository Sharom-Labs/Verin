# Elementary function rules

Scope: `verin-elementary-functions` (as built 2026-12-17, names pending
approval where marked). `exp`, `log`, `sin`, `cos`, `tan`, `sqrt`, the
inverse trigonometric functions `arcsin`, `arccos`, `arctan`, the two-coordinate `arctan`, the
hyperbolic functions `sinh`, `cosh`, `tanh` and their inverses `arsinh`,
`arcosh`, `artanh` (see [Inverse trigonometric and hyperbolic
functions](#inverse-trigonometric-and-hyperbolic-functions)), and the
constants `pi`, `E`, `I`, over finite complex scalars. Same standard of care
as the [core rules](core-function-rules.md): every rule has a validity
condition, a guard where definedness is lost, and a Lean theorem in
`lean/Verin/Rules/Elementary.lean`. See also [numbers](numbers.md) and
[principles](principles.md). The complex parts (`abs`, `conjugate`,
`real_part`, `imaginary_part`, `sign`, `phase`) live in the same crate and
have their own page: [complex-part rules](complex-part-rules.md).

## Python constructors

Import `exp`, `log`, `sin`, `cos`, `tan`, and `sqrt` from `verin`. They accept
Verin expressions, Python integers, and exact `fractions.Fraction` operands.
Use `Float(value, read_as="printed")` to interpret a Python float by its
printed decimal, or `read_as="stored"` to preserve its stored binary value.
The constants `pi`, `E`, and `I` are exact Verin values, not floating-point
approximations. `exp` retains its deferred-by-default behavior (including
matrix exponentials); the other five constructors are eager.

```python
from fractions import Fraction
from verin import E, I, Integer, Symbol, log, pi, sin, sqrt

x = Symbol("x")
assert sin(pi / 2) == Integer(1)
assert sqrt(Fraction(9, 4)) == sqrt(9) / 2
assert log(E) == Integer(1)
assert sqrt(-1) == I
d = sin(x).derivative(x)
```

The same declarations provide typed Rust and C constructors.

## Meaning and definedness

| Verin | Lean (Mathlib) | Defined |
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
0`). Both are junk values, so Verin does not follow them: `logValue` and
`tanValue` return `none` there, construction of `log(0)` or `tan(π/2)` raises
`Undefined`, and a rewrite that loses `z ≠ 0` adds the guard. A call such as
`log(x)` for unknown `x` is kept with no guard: like `x^-1`, the node itself is
only defined where its argument allows (core's erasure check `D(t)` leaves
that condition, `x ≠ 0` here and `cos z ≠ 0` for `tan z`, when it drops the call). The functions defined everywhere (`exp`, `sin`,
`cos`, `pi`, `E`, and those marked "everywhere" below) carry the registry
property `total` instead, so `D(t)` drops their calls like symbols:
`exp(x)·exp(x)⁻¹` is `1` (proposed 2026-12-17, see
[open questions](open-questions.md)).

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
the printed `ℯ` follow at once, as in SymPy and Mathematica. *Why `E^u`
constructs `exp(u)`* (decided 2026-12-17, the anticipated later rule): the
principal power is `E^u = exp(u·log E) = exp(u)` for every complex `u`, with
no guard, so the two spellings are one node, as in SymPy and Mathematica.
Kept apart, every rule written for `exp` (derivatives, integration, limits,
Rubi's rules) missed `E^x`: `∫ E^x` stayed unevaluated. Core's power rule
does it for a base with the property `"exponential_base"`, which only `E`
has.

`—` means no additional guard. `N(x)` is `x ≠ 0` via `Construction::require`,
omitted when the facts prove it and `Undefined` when they refute it.

## exp

| Input → result | Required evidence | Extra guard | Lean certificate steps |
|---|---|---|---|
| `exp(0) → 1` | Argument proved zero | — | `Verin.Rules.expZero` |
| `exp(1) → E` | Exact one | — | `Verin.Rules.expOne` |
| `E^u → exp(u)` (core's power rule) | Any `u`: the base is the constant `E` | — | `Verin.Rules.eulerPower` |
| `exp(log x) → x` | Any `x` (log already excludes zero) | `N(x)` | `Verin.Rules.expLog`, `Verin.Rules.logDomain` |
| `exp(z + 2πik) → exp(z)` | Exact rational multiples of `πi` reduced into `(-1, 1]`; symbolic terms `c·n·π·i` with `c` an even integer and all other factors integral by facts | — | `Verin.Rules.expPeriodic` (`Verin.Rules.integerMultiply` for symbolic `n`) |
| `exp(z + πi) → -exp(z)` | Remaining multiple exactly 1, `z` not empty | — | `Verin.Rules.expAntiperiodic` |
| `exp(qπi) → (-1)^q` | Pure exact rational multiple `q` (after the period reduction); power construction reduces `(-1)^q` to `±(-1)^f`, so `exp(πi/2) → I`, `exp(-πi/2) → -I`, `exp(πi/3) → (-1)^(1/3)`, `exp(πi) → -1` | — | `Verin.Rules.expMinusOnePower` |
| Otherwise keep | | — | `Verin.Rules.keep` |

## log

| Input → result | Required evidence | Extra guard | Lean certificate steps |
|---|---|---|---|
| `log(0) → Undefined` | Argument proved zero | Failed `N(0)` | `Verin.Rules.rejectLogZero` |
| `log(1) → 0` | Exact one | — | `Verin.Rules.logOne` |
| `log(-1) → π·I` | Exact minus one (argument +π) | — | `Verin.Rules.logMinusOne` |
| `log(E) → 1` | The constant `E` | — | `Verin.Rules.logE` |
| `log((-1)^f) → fπi` | Rational `-1 < f ≤ 1` (canonical `0 < f < 1`); so `log(I) → πi/2` | — | `Verin.Rules.logMinusOnePower` |
| `log(-(-1)^f) → (f-1)πi` | Rational `0 < f ≤ 2`; so `log(-I) → -πi/2` | — | `Verin.Rules.logNegatedMinusOnePower` |
| `log(exp z) → z` | `z` real by facts | — | `Verin.Rules.logExpReal` |
| `log(exp(r + qπi)) → r + qπi` | Every other term real by facts, `-1 < q ≤ 1` exact rational | — | `Verin.Rules.logExpShift`, `Verin.Rules.realAdd` |
| Otherwise keep (also `log(exp z)` for complex `z`) | | — | `Verin.Rules.keep` |

`log(exp z) = z` holds exactly when `-π < Im z ≤ π`; facts can prove that only
through reality, or through an explicit rational multiple of `πi` (which
`exp` has already reduced into the principal strip, so `log(exp(r + 3πi/2))`
gives `r - πi/2`).

## sin, cos, tan

| Input → result | Required evidence | Extra guard | Lean certificate steps |
|---|---|---|---|
| `sin(0) → 0`, `cos(0) → 1`, `tan(0) → 0` | Argument proved zero | — | `Verin.Rules.sinZero`, `Verin.Rules.cosZero`, `Verin.Rules.tanZero` |
| `f(z + 2πk) → f(z)` (`tan`: `πk`) | Exact rational multiples of `π` reduced into `(-1, 1]` (`tan`: `(-1/2, 1/2]`); symbolic `c·n·π` with `c` a multiple of the period and integral factors | — | `Verin.Rules.sinPeriodic`, `Verin.Rules.cosPeriodic`, `Verin.Rules.tanPeriodic` (`Verin.Rules.integerMultiply`) |
| `sin(z + π) → -sin z`, `cos(z + π) → -cos z` | Remaining multiple exactly 1, other terms present | — | `Verin.Rules.sinAntiperiodic`, `Verin.Rules.cosAntiperiodic` |
| `f(-a) → ±f(a)` (odd `sin`, `tan`; even `cos`) | `a` a negative number, a product with a negative rational coefficient, or a negative multiple of `π` | — | `Verin.Rules.sinNegate`, `Verin.Rules.cosNegate`, `Verin.Rules.tanNegate` |
| `f(qπ)` for `q` in `{0, 1/6, 1/4, 1/3, 1/2}` → table value | After reduction; `sin`/`cos` reach `(1/2, 1]` through the supplement | — | `Verin.Rules.sinPiDivSix`, `Verin.Rules.sinPiDivFour`, `Verin.Rules.sinPiDivThree`, `Verin.Rules.sinPiDivTwo`, `Verin.Rules.cosPiDivSix`, `Verin.Rules.cosPiDivFour`, `Verin.Rules.cosPiDivThree`, `Verin.Rules.cosPiDivTwo`, `Verin.Rules.tanPiDivSix`, `Verin.Rules.tanPiDivFour`, `Verin.Rules.tanPiDivThree`, `Verin.Rules.sinSupplement`, `Verin.Rules.cosSupplement`, `Verin.Rules.squareRootReal` |
| `tan(π/2 + kπ) → Undefined` | After reduction, exactly `1/2` | Raises (cos is zero) | `Verin.Rules.tanPole` |
| Otherwise keep (an unlisted reduced angle such as `sin(2π/5)` stays) | | — | `Verin.Rules.keep` |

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
| `exp z` nonzero | Always | `Verin.Rules.expNonzero` |
| `exp z` positive real | `z` real | `Verin.Rules.expPositive` |
| `sin z`, `cos z`, `tan z` real | `z` real (`tan`: where defined) | `Verin.Rules.sinReal`, `Verin.Rules.cosReal`, `Verin.Rules.tanReal` |
| `log z` real | `z` positive real | `Verin.Rules.logReal` |
| `log z` positive / negative | `z` an exact rational above / below one | `Verin.Rules.logPositive`, `Verin.Rules.logNegative` |
| `pi`, `E` positive real | Always | `Verin.Rules.piPositive`, `Verin.Rules.eulerPositive` |

Facts cannot express `-1 ≤ sin x ≤ 1`; nothing is claimed about it.

## Counterexamples

`lean/Verin/MustFail/Elementary.lean` proves that these tempting rules are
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

## Inverse trigonometric and hyperbolic functions

**Approved 2026-12-18.** The shared declarations expose `arcsin`, `arccos`,
`arctan`, `sinh`, `cosh`, `tanh`, `arsinh`, `arcosh`, `artanh`, `sec`, `csc`,
`cot`, `sech`, `csch`, and `coth` in Python, Rust, C and the parser. Inverse
circular functions use `arc-`. Inverse hyperbolic functions use `ar-` for
“area”, following ISO 80000-2 and Mathlib.

Use `arctan(z)` for one argument, or `arctan(x=1, y=2)` for the angle of a
point. The two-coordinate form requires both keywords in Python and in text.
Rust `arctan_xy(x, y)`, C `verin_arctan_xy(ctx, x, y, …)` and Lean
`Rules.arctanXYValue x y` take x first. The Lean definition uses Mathlib's
`Complex.arg (x + y * I)` with Verin's definedness check. Names and argument
order in Verin's Lean definitions follow its API and Mathlib where applicable.

`asin`, `acos`, `atan`, `asinh`/`arcsinh`, `acosh`/`arccosh`, and
`atanh`/`arctanh` are not aliases. Python attribute access, parser calls and C
lookup suggest the approved name. Both `atan2` and `arctan2` suggest
`arctan(x=…, y=…)`. Rules recognize the named functions through their descriptors.

### Meaning, branches, and cuts

Mathlib has only real `arcsin`, `arccos`, `arsinh`, `arcosh`, `artanh` and a
complex `arctan` that is not odd on its lower cut (`MustFail.mathlibArctanNotOdd`),
so Verin defines each through the principal `log` (argument in `(-π, π]`)
and the principal square root `√t = t^(1/2)`, in
`lean/Verin/Rules/InverseTrigonometric.lean` and `Hyperbolic.lean`. These are
Kahan's formulas ("Branch cuts for complex elementary functions", 1987),
which give the same cuts as DLMF §4.23 and §4.37 and, on the cuts, the values
of counterclockwise continuity (the same rule that puts `log(-1) = πi`). SymPy
and mpmath give the same values everywhere, cuts included (checked at `±2`,
`±2i`, `i/2` for all six). Mathematica documents the same cut sets; its
values on the cuts were not checked here.

| Verin | Definition | Defined | Cuts (value on the cut) |
|---|---|---|---|
| `arcsin z` | `-i log(iz + √(1 - z²))` | everywhere | `(-∞, -1)`, `(1, ∞)` (from above on the left, from below on the right) |
| `arccos z` | `π/2 - arcsin z` | everywhere | as `arcsin` |
| `arctan z` | `(log(1 + iz) - log(1 - iz)) / (2i)` | `z ≠ ±i` (`arctanValue`, `1 + z² ≠ 0`) | imaginary axis beyond `±i` (from the right above, from the left below) |
| `arctan(x=x, y=y)` | `arg(x + iy)` in `(-π, π]` | `y`, `x` real, not both zero (`arctanXYValue`) | `x < 0, y = 0` gives `π` (from above) |
| `sinh z`, `cosh z` | Mathlib's `Complex.sinh`, `Complex.cosh` | everywhere | — |
| `tanh z` | `sinh z / cosh z` | `cosh z ≠ 0` (`tanhValue`; Mathlib's `tanh` is junk there) | — |
| `arsinh z` | `log(z + √(1 + z²))` | everywhere | imaginary axis beyond `±i` |
| `arcosh z` | `log(z + √(z + 1)·√(z - 1))` | everywhere | `(-∞, 1)`; not `log(z + √(z² - 1))`, which differs for `Re z < 0` (`MustFail.arcoshSquareForm`) |
| `artanh z` | `(log(1 + z) - log(1 - z)) / 2` | `z ≠ ±1` (`artanhValue`) | `(-∞, -1]` (from above), `[1, ∞)` (from below) |

`arcsin`, `arctan`, `arsinh`, `artanh` are odd everywhere, cuts included
(`arcsinNegate`, ...): the single-quotient forms some systems use are not.
*Why the two-coordinate `arctan` is undefined for complex arguments:* the angle of a point is a
real notion and Mathlib has no complex extension; SymPy's and Mathematica's
extensions through `log` are a separate function if ever wanted (confirmed 2026-12-19: real coordinates only; no complex extension until a use case needs one).
**Reciprocal spellings.** `sec`, `csc`, `cot`, `sech`, `csch`, `coth` are
spellings like `sqrt`: `sec(z)` constructs `cos(z)^-1`, `cot(z)` constructs
`cos(z)·sin(z)^-1` (so `cot(π/2) = 0`, not undefined as `1/tan` would be),
and the hyperbolic ones the same over `cosh`, `sinh`. None exists as a node,
so `sin`, `cos`, and the power rules decide everything about them (the design
already reads `sqrt` this way; a node of their own would need its own copy of
every rule). They cite nothing: the spelling is the definition. `coth(±∞)` is
`tanh(±∞) = ±1`, since the product would be `∞·0`.

### Rules

| Input → result | Required evidence | Extra guard | Lean certificate steps |
|---|---|---|---|
| `arcsin(v) → θ` for `v = sin θ` in `{0, 1/2, √2/2, √3/2, 1}` | Exact table value in the `sin` table's canonical form (`(1/2)·2^(1/2)`, also reached from `1/√2`) | — | `arcsinSin` and the `sin` table theorem (`sinPiDivSix`, ...; `squareRootReal`) |
| `arccos(v) → θ` for `v = cos θ`, `θ ∈ {0, π/6, ..., π}` (negative values through the supplement: `arccos(-1/2) = 2π/3`) | Exact table value or its negation | — | `arccosCos`, `cosSupplement`, the `cos` table theorem |
| `arctan(v) → θ` for `v ∈ {0, √3/3, 1, √3}` | Exact table value | — | `arctanTan`, the `tan` table theorem |
| `arcosh(v) → θi` for `v = cos θ`, `θ ∈ [0, π]` (`arcosh(1) = 0`, `arcosh(0) = πi/2`, `arcosh(-1) = πi`) | Exact table value or its negation | — | `arcoshCos`, `cosSupplement`, the `cos` table theorem |
| `arsinh(0) → 0`, `artanh(0) → 0` | Argument proved zero | — | `arsinhZero`, `artanhZero` |
| `f(-a) → -f(a)` for `arcsin`, `arctan`, `arsinh`, `artanh` | `a` a negative number or a product with a negative coefficient | — | `arcsinNegate`, `arctanNegate`, `arsinhNegate`, `artanhNegate` |
| `arccos(-a) → π - arccos(a)` | `a` a negative number (symbolic `arccos(-x)` stays) | — | `arccosNegate` |
| `arctan(±i)`, `artanh(±1)` → `Undefined` | Exact `±I`, `±1` | Raises | `rejectArctanImaginaryUnit`, `rejectArtanhOne` |
| `arctan(x=0, y=0)` → `Undefined` | Both arguments proved zero | Raises | `rejectArctanXYOrigin` |
| `arctan(x=a, y=b)` for rational coordinates with a known exact angle | `a > 0`: `arctan(b/a)`; `a < 0`: `arctan(b/a) ± π` (`+` for `b ≥ 0`); `a = 0`: `±π/2` | — | `arctanXYRightHalf`, `arctanXYUpperLeft`, `arctanXYLowerLeft`, `arctanXYUp`, `arctanXYDown` |
| `arctan(x=x, y=y) → arctan(y/x)` | `x` positive real and `y` real by facts, except for rational coordinate pairs (without `y` real the result would be defined where the input is not) | — | `arctanXYRightHalf` |
| `sinh(0) → 0`, `cosh(0) → 1`, `tanh(0) → 0` | Argument proved zero | — | `sinhZero`, `coshZero`, `tanhZero` |
| `f(-a) → ±f(a)` (odd `sinh`, `tanh`; even `cosh`) | As for `sin` | — | `sinhNegate`, `coshNegate`, `tanhNegate` |
| `sinh(log r) → (r - 1/r)/2`, `cosh(log r) → (r + 1/r)/2`, `tanh(log r) → (r² - 1)/(r² + 1)` | `r` an exact nonzero rational (so `cosh(log 2) = 5/4`): the result is a rational, a unique canonical form | — | `sinhLog`, `coshLog`, `tanhLog` |
| `sin(arcsin z)`, `cos(arccos z)`, `sinh(arsinh z)`, `cosh(arcosh z)` → `z` | Any `z` (sound on the cuts too) | — | `sinArcsin`, `cosArccos`, `sinhArsinh`, `coshArcosh` |
| `tan(arctan z) → z`, `tanh(artanh z) → z` | Any `z` | `1 + z² ≠ 0`, `1 - z² ≠ 0` (omitted when facts prove it, e.g. real `z` for `arctan`) | `tanArctan`, `tanhArtanh` |
| Otherwise keep | | — | `keep` |

Values that fold are exactly those whose result is a rational multiple of
`π` (times `i` for `arcosh`) or a rational: forms that are already unique.
Not folded (kept as calls): other inverse values (`arcsin(1/3)`), and
`arsinh(sinh z)`-style compositions, which hold only on a strip:
`lean/Verin/MustFail/InverseFunctions.lean` refutes `arcsin(sin z) = z`
(`arcsinSinUnrestricted`, at `π`), `arccos(cos z) = z` (at `2π`),
`arctan(tan z) = z` (at `π`), `arsinh(sinh z) = z` (at `πi`),
`arcosh(cosh z) = z` (at `2πi`), `artanh(tanh z) = z` (at `πi`),
`arctan(x=x, y=y) = arctan(y/x)` for `x ≠ 0` (`arctanXYAsArctan`, at `(-1, 0)`),
`arcosh z = log(z + √(z² - 1))` (`arcoshSquareForm`, at `-2`), `arcsin` real
on all reals (`arcsinNotAlwaysReal`, at `2`), Mathlib's `tanh(πi/2) = 0`
(`tanhPoleNotZero`), and the oddness of Mathlib's `Complex.arctan`
(`mathlibArctanNotOdd`).

### Facts on kept calls

| Fact | Sufficient condition | Lean certificate steps |
|---|---|---|
| `arctan x`, `sinh x`, `tanh x`, `arsinh x` real with the sign of `x` | `x` real | `arctanReal`, `arctanPositive`, `arctanNegative`, `sinhReal`, `sinhPositive`, ..., `arsinhNegative` |
| `cosh x` positive real | `x` real | `coshPositive` |
| `arcsin x` real with the sign of `x` | `x` an exact rational in `[-1, 1]` | `arcsinReal`, `arcsinPositive`, `arcsinNegative` |
| `arccos x` real, positive (nonnegative at 1) | `x` an exact rational in `[-1, 1]` | `arccosReal`, `arccosPositive`, `arccosNonnegative` |
| `artanh x` real with the sign of `x` | `x` an exact rational in `(-1, 1)` | `artanhReal`, `artanhPositive`, `artanhNegative` |
| `arcosh x` real, positive above 1 | `x` an exact rational `≥ 1` | `arcoshNonnegative`, `arcoshPositive` |
| `arctan(x=x, y=y)` real, with the sign of `y` | Always real (defined only for real arguments); sign when `y`'s is known | `arctanXYReal`, `arctanXYPositive`, `arctanXYNegative` |

Facts cannot express `|x| ≤ 1` for a symbol, so `arcsin(x)` of a real
symbol is not claimed real.

### Enclosures

Each new function has an `"enclosure"` hook with the convention above
(the two-coordinate `arctan` takes the precision and two boxes). The code is in new files under
`crates/elementary-functions/src/enclosure/` (`hyperbolic.rs`,
`inverse_trigonometric.rs`, `inverse_hyperbolic.rs`,
`inverse_hyperbolic_tangent.rs`, `point_angle.rs`, `square_root.rs`,
`intervals.rs`, `near_zero.rs`), built only on the public enclosure
operations (`exponential`, `logarithm`, `inverse_tangent`, `pi_ball`, the
complex `sine_and_cosine`, and ball arithmetic). The working precision is
`p + 24`.

| Function | Real | Complex |
|---|---|---|
| `sinh`, `cosh` | from `e^x` and `1/e^x`, extra bits near `sinh 0` | `sinh x cos y + i cosh x sin y` (and `cosh` alike) |
| `tanh` | `(E - 1)/(E + 1)`, `E = e^(2|x|)`; saturates to `±1` within `2^-(p+24)` for `|x| ≥ p + 24` | `(sinh 2x + i sin 2y)/(cosh 2x + cos 2y)`; a denominator box containing 0 is refused |
| `arcsin`, `arccos` | `atan` forms with arguments at most 1, `1 - x² = (1 - x)(1 + x)`; `arccos` stays relative near 1; `|x| > 1` through `arcosh|x|` | Kahan: `s = √(1 - z)`, `t = √(1 + z)`; `arcsin = atan2(Re z, Re(st)) + i arsinh(Im(s̄t))`, `arccos = 2 atan2(Re s, Re t) + i arsinh(Im(t̄s))` |
| `arctan` | `inverse_tangent` at the midpoint | `-i artanh(iz)` |
| `arsinh` | `sign · log(|x| + √(1 + x²))` | `-i arcsin(iz)` |
| `arcosh` | `log(x + √((x - 1)(x + 1)))` for `x ≥ 1`; `i arccos x` on `[-1, 1]`; `arcosh|x| + iπ` below | Kahan: `arsinh(Re(s̄t)) + 2i atan2(Im s, Re t)`, `s = √(z - 1)`, `t = √(z + 1)` |
| `artanh` | `log1p(2x/(1 - x))/2` inside `(-1, 1)`; outside, real part `log1p(2/(x - 1))/2`, imaginary part `∓π/2` | real part `log1p(4x/((1 - x)² + y²))/4`, imaginary part `(arg(1 + z) - arg(1 - z))/2` |
| `arctan(x=x, y=y)` | `atan(y/x)`, `±π/2 - atan(x/y)`, or `atan(y/x) ± π`, whichever has a quotient at most 1 in size | arguments must be real |

Odd functions near 0 (`M² ≤ 2^-(p+24)`, `M = |m| + r`) skip the series:
`m ± (|m|³ + r(1 + 2M²))`. The complex square root is principal, taken from
above on the negative axis. Each formula is used only where it holds on the
whole box. A radius widens the result through a derivative bound at the
point nearest the singularity, or by evaluating both ends of a monotone
function near it. Real results have an exactly zero imaginary part.

Cut sides match the table above. A box that reaches a cut from the wrong side
or straddles it is refused as not determined. `Im(1 ∓ z) = ∓Im z` exactly, so
a box decides its side with no cancellation. Exactly `±i` (`arctan`), exactly
`±1` (`artanh`), and the two-coordinate `arctan` at an exact origin or with an argument whose
imaginary part excludes 0 are `Undefined`. the two-coordinate `arctan` is refused when an
imaginary part contains 0 but is not exactly 0, when a box touches the
origin, or when `y` straddles 0 with `x < 0`. Real balls across `±1` get a
complex box. Parts beyond `2^(2^20)`, or radii more than `2^20` bits away in
size from their midpoint, are refused.

Tests store about 70 60-digit mpmath references (real points, every
quadrant, both sides of every cut, `1 ± 2^-20`, the imaginary axis) and
check widths below `2^-(p-8)`. Slow sweeps check that each inverse composed
with its forward function gives the argument back inside the principal
range, that `sinh`, `cosh`, and `tanh` agree with `exp`, that boxes contain
their corners, and that cut points match the limit from their own side. Cost
in a test build at 64 bits: about 6 µs (`arctan`) to 20 µs real, 24 to 33 µs
complex for `sinh`, `cosh`, `tanh`, `arctan`, `artanh`, and about 80 µs
complex for `arcsin`, `arccos`, `arsinh`, `arcosh` (two complex square
roots each; a fused pair would be cheaper). `cosh` with a radius near 0 is
wider than needed by about `coth m`.

## Printing and parsing

The new functions print by name (`arcsin(x)`, `arctan(x=x, y=y)`) and parse
back. LaTeX uses the operator commands `\arcsin`, `\arccos`, `\arctan`,
`\sinh`, `\cosh`, `\tanh`, and `\operatorname{arsinh}` (and `arcosh`,
`artanh`) for the others. The one-line printer prints a call whose
arguments are all one node (`f(e, e)`) once and copies the text, so a DAG
such as nested `arctan(x=e, y=e)` prints in time linear in its output.

`E` prints `ℯ` (U+212F) and `(-1)^(1/2)` prints `ⅈ` (U+2148) in the one-line
form; the parser reads both back (character-table entries naming `E` and
`I`), and also the names `pi`, `E`, `I`, so `3 + 4*I` is exact. Plain `e` and
`i` stay ordinary symbols. `π` was already the Greek letter of `pi`; `√x` is
the core power. Code form keeps `E`, `pi`, and `(-1)**Rational(1, 2)`.

## Pending approval

- Glyphs `ℯ` and `ⅈ` (rather than plain `e`, `i`, which would clash with
  symbols of those names).
- The property name `"enclosure"` and its eight-integer box convention.
  the two-coordinate `arctan` takes the precision and two boxes (`x`, then `y`).
- `I` constructing `(-1)^(1/2)`; `exp(1)` constructing `E`.

## Lambert W (approved 2026-12-19)

`lambert_w(z, branch=0)` inverts `w·exp(w)`; C `verin_lambert_w(ctx, z, branch, …)`.
`branch` is an integer or a symbol declared in `Integers`; anything else raises
`InvalidArgument`. Branches follow Corless et al. (1996), as Mathematica, SymPy, mpmath,
and Maple do: `0` is principal (real for `z ≥ -1/e`, cut `(-∞, -1/e]`), `-1` is the lower
real branch (real on `[-1/e, 0)`, meeting branch 0 at `-1/e` where both are `-1`), every
other `k` is non-real with cut `(-∞, 0]` and undefined at 0. The solver returns both real
branches on `(-1/e, 0)` and merges them at `-1/e`; the full complex solution is
`ImageSet(lambert_w(z, branch=k), k)` over the integers. Complex completeness is not
claimed until the other branches are built; until then they stay unevaluated.

The exact constructor recognizes `W₀(0) = 0`, `W₀(e) = 1`, and
`W₀(-1/e) = W₋₁(-1/e) = -1`. The real solver and certified numerical
evaluation support the two real branches above. Numerical evaluation
brackets the monotone inverse and declines to certify a value if the
input enclosure straddles the branch boundary. The argument derivative
is guarded to the open real branch; see [special functions](special-functions.md#lambert-w-and-lerch-transcendent).

## Hyperbolic functions at rational multiples of πi (approved 2026-12-19)

Scoped exactly like the `sin`, `cos`, and `exp` rules: only when the argument is literally
an exact rational `q` times `πi`, after reducing by the period `2πi` (`tanh`: `πi`),
`sinh(qπi) → i·sin(qπ)`, `cosh(qπi) → cos(qπ)`, `tanh(qπi) → i·tan(qπ)`, and only when the
`sin`/`cos`/`tan` table gives an exact value (`sinh(πi/2) = i`; `sinh(πi/7)` stays). Symbolic
`sinh(i·x)` is never expanded. `tanh` at a pole (`tanh(πi/2)`) is an exact division by zero
and raises. Each rule ships with its Lean proof and a must-fail case.

