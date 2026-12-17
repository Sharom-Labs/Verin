# Core scalar construction rules

Scope: `cedar-core-functions`, finite complex scalars only. `^` here means
`Power`, `sqrt(t)` means `Power(t, 1/2)`. The elementary-functions crate owns
the separate `Sqrt` name. This is construction, not a decision procedure or a
complete algebraic normal form. See [conditions](construction-and-conditions.md),
[numbers](numbers.md) and [principles](principles.md).

## Meaning and definedness

For `x ≠ 0` use Mathlib's principal complex power `exp(log(x) a)`, with
`-π < arg(x) ≤ π`. This includes the negative real axis with argument **+π**.
Even if a negative real has a real odd root, this is not a real-root operator:
`(-8)^(1/3)` is `1 + i sqrt(3)`, not `-2`.

At zero, `0^0 = 1` (empty product), and `0^a = 0` for `Re(a)>0`. For the
latter, the argument factor `exp(-arg(x) Im(a))` stays bounded as `x → 0`.
Other nonzero exponents at zero are undefined, even though Mathlib totalizes
those values. `PowerDefined x a` means `x ≠ 0 ∨ a = 0 ∨ 0 < Re(a)`.
Rust currently sees only real sign bits, not the sign of a complex real part;
it keeps undecided powers intact. `sqrt(t)` lowers to `Power(t, 1/2)`.

Facts are sufficient conditions, not tests by failure. All inputs must be
defined. Guards already on arguments float up in the kernel. In the tables
`—` means **no additional guard**. `N(x)` means `NotEqual(x, 0)` via
`Construction::require`, omitted on proof, `Undefined` on refutation. `D(t)`
means retain the domain of an erased subtree, as specified below.

The last column names checked certificate steps in `lean/Cedar/Rules`.
`ℂ` arguments are values, not potentially undefined expressions. `powerValue`
returns `none` outside `PowerDefined`, not Mathlib's junk value. A hypothesis
named `defined` (or `_defined`) asks for the **source** domain, never an extra
restriction on it. Where a rewrite transports a possible pole, the domain
lemma proves equivalence and the value lemma proves equality there. `D(t)`
composes the local domain steps over the tree; `eraseProduct` and `eraseTerms`
show how to use the resulting `Option.isSome` proof. The proofs concern
mathematical steps, not the Rust traversal, budget policy or implementation of
integer arithmetic. `lake build` in `lean/` runs `Cedar.Audit` and checks the
counterexamples in `Cedar.MustFail`.

## Arithmetic and domains

| Input → result | Required evidence or restriction | Extra guard | Lean certificate steps |
|---|---|---|---|
| Flatten, permute scalars in sums/products | Associative; only commuting arguments sorted | — | `Cedar.Rules.addFlatten`, `Cedar.Rules.multiplyFlatten`, `Cedar.Rules.addSwap`, `Cedar.Rules.multiplySwap` |
| Remove additive zero / multiplicative one; empty → 0 / 1; singleton → operand | Kernel integer identities; scalar laws | — | `Cedar.Rules.removeZero`, `Cedar.Rules.removeOne`, `Cedar.Rules.emptySum`, `Cedar.Rules.emptyProduct`, `Cedar.Rules.singletonSum`, `Cedar.Rules.singletonProduct` |
| Rational sums/products → reduced rational, denominator one → integer | Exact leaves within budget; integers included | — | `Cedar.Rules.rationalAdd`, `Cedar.Rules.rationalMultiply`, `Cedar.Rules.rationalInteger` |
| `c t + d t → (c+d)t` | Equal ordered nonnumeric factors, exact rational coefficients (implicit 1); includes constants | `D(t)` if coefficient vanishes | `Cedar.Rules.collectTerms`, `Cedar.Rules.implicitCoefficient`, `Cedar.Rules.eraseTerms` |
| `0 t → 0` | Finite and erasable, never infinity | `D(t)` | `Cedar.Rules.zeroProduct`, `Cedar.Rules.eraseProduct` |
| `x x → x^2`, `x x^a → x^(1+a)` | Plain factor has exponent 1; same restrictions as next rows | As below | `Cedar.Rules.squareFactor`, `Cedar.Rules.mergeFactor` |
| `∏ x^a → x^(Σ a)` | Same base and either `x ≠ 0` proved or **all** exponents have positive real part (Rust recognizes positive reals) | — | `Cedar.Rules.mergePowers`, `Cedar.Rules.mergePositive`, `Cedar.Rules.mergeList`, `Cedar.Rules.mergeDomain`, `Cedar.Rules.positiveSum` |
| Same merge, even with unknown exponents | Some exponent strictly negative real, hence the input already excludes zero | `N(x)` unless sum provably negative (pole remains); zero sum still needs the original pole guard | `Cedar.Rules.negativeMergeDomain`, `Cedar.Rules.mergePowers`, `Cedar.Rules.mergeList`, `Cedar.Rules.retainedPole` |
| `x x^(-1) → 1` | Preceding row, including the case of an explicitly vanishing sum | `N(x)` for the inverse, `D(x)` on erasure | `Cedar.Rules.cancelInverse` |
| Other powers of a possibly zero base | Keep unknown powers as whole factors; identical whole factors may square | — | `Cedar.Rules.keep`, `Cedar.Rules.squareFactor` |
| `D(t)` on dropping a subtree | Visit shared nodes once. Numbers, symbols, and slots are total; recurse through sums, products, both power arguments, and calls of functions with the `total` property or of declared functions (proposed 2026-12-17, see [open questions](open-questions.md)). `log` of an argument whose facts say nonzero is defined (`Cedar.Rules.logDomain`; 2026-12-17, limits branch). A power with nonzero base or nonnegative real exponent adds nothing. For negative real exponent require nonzero base. Veto erasure for unclassified powers or other calls. | Union of all such `N(base)`; commit only after entire check succeeds | `Cedar.Rules.binaryDomain`, `Cedar.Rules.powerDomain`, `Cedar.Rules.powerAt`, `Cedar.Rules.positiveDomain`, `Cedar.Rules.nonnegativeDomain`, `Cedar.Rules.nonpositiveDomain`, `Cedar.Rules.applicationDomain` |

For example `0 (1 + x^(-1))` becomes guarded zero. `0 x^a` stays intact for
unknown `x,a`: a blanket `x ≠ 0` would lose the valid points `(0,1)` and `(0,0)`. Likewise
one cannot justify combining arbitrary exponents just by looking at their
sum: `-1 + 2` is positive but the original product has a pole at zero.
A rational coefficient remains separate from powers, e.g. `2 sqrt(2)`, so
like terms still have matching keys. Powers of positive rationals in one product
merge into the canonical radical form (see Powers).

## Powers

| Input → result | Required evidence or restriction | Extra guard | Lean certificate steps |
|---|---|---|---|
| `E^u → exp(u)` | First, for every `u`: a base with the function property `"exponential_base"` (only `E`, set by the elementary functions; see [elementary rules](elementary-function-rules.md)) | — | `Cedar.Rules.eulerPower` |
| `x^1 → x` | Exact one | — | `Cedar.Rules.exponentOne` |
| `0^a → 0` | `Re(a)>0` | `D(base), D(a)` | `Cedar.Rules.baseZero`, `Cedar.Rules.positiveDomain` |
| `0^a → Undefined` | `Re(a) ≤ 0`, `a ≠ 0` | Failed `N(0)` | `Cedar.Rules.rejectZero` |
| `x^0 → 1` | Zero exponent, including `0^0` | `D(x), D(exponent)` | `Cedar.Rules.exponentZero`, `Cedar.Rules.zeroExponentValue` |
| `1^a → 1` | Exact one, even complex exponent | `D(a)` | `Cedar.Rules.baseOne` |
| `r^n → rational` | Nonzero rational `r`, exact integer `n`, budget below; `(-1)^n` by parity | — | `Cedar.Rules.rationalPower`, `Cedar.Rules.evenMinusOne`, `Cedar.Rules.oddMinusOne` |
| `(-1)^r → ±(-1)^f` | Nonintegral rational `r = n + f`, `n = ⌊r⌋`, `0 < f < 1`; `+` for even `n`, `-` for odd `n`; `n = 0` keeps. So `(-1)^(3/2) → -ⅈ`, `(-1)^(5/3) → -(-1)^(2/3)` | — | `Cedar.Rules.evenShiftMinusOne`, `Cedar.Rules.oddShiftMinusOne` |
| `r^a → c ∏ m_f^f` | Positive rational `r`, nonintegral rational `a`; canonical radical form below. So `12^(1/2) → 2·3^(1/2)`, `4^(1/4) → 2^(1/2)`, `2^(3/2) → 2·2^(1/2)`, `2^(-1/2) → (1/2)·2^(1/2)`, `(2/3)^(1/2) → (1/3)·6^(1/2)`, `12^(1/3) → 2^(2/3)·3^(1/3)`, `(8/27)^(2/3) → 4/9` | — | `Cedar.Rules.positiveProductPower`, `Cedar.Rules.positiveInversePower`, `Cedar.Rules.positiveTower`, `Cedar.Rules.positiveIntegerPart` |
| `∏ rᵢ^aᵢ → c ∏ m_f^f` in a product | Two or more factors that are powers of positive rationals with rational exponents, unless already pairwise coprime integer bases with distinct exponents. So `2^(1/2)·3^(1/2) → 6^(1/2)`, `6^(1/2)·2^(1/2) → 2·3^(1/2)`, `2^(1/2)·2^(1/3) → 2^(5/6)`; `2^(1/2)·3^(1/3)` stays | — | As above, `Cedar.Rules.mergePowers`, `Cedar.Rules.rationalMultiply` |
| `(c ∏ rᵢ^aᵢ)^b → c' ∏ m_f^f` | Positive rational `c`, powers of positive rationals with rational `aᵢ`, nonintegral rational `b`: every factor is a positive real. So `(2·3^(1/2))^(1/2) → 2^(1/2)·3^(1/4)` | — | As above |
| `(-r)^a → r^a (-1)^a` | Negative rational `-r`, nonintegral rational `a`; then `r^a` folds by the row above and `(-1)^a` reduces. So `(-4)^(1/2) → 2ⅈ`, `(-8)^(1/3) → 2(-1)^(1/3)`, `(-2)^(1/2) → √2·ⅈ`, `(-4)^(3/2) → -8ⅈ` | — | `Cedar.Rules.negativeBase` |
| `y^a → (-y)^a (-1)^a` | `y` a nonpositive real by facts (not a number), nonintegral rational `a`; so `(-p)^(1/2) → √p·ⅈ` for `p ≥ 0` and `n^(1/3) → (-n)^(1/3)(-1)^(1/3)` for `n < 0` | — (`-1 ≠ 0`, so the domain is unchanged, also at `y = 0`) | `Cedar.Rules.negativeBase`, `Cedar.Rules.negativeBaseDomain` |
| `((-1)^f)^b → (-1)^(f b)` | Rational `f` with `-1 < f ≤ 1`, any `b` (also symbolic or complex) | — | `Cedar.Rules.reducedMinusOneTower` |
| `(-(-1)^f)^b → (-1)^((f-1) b)` | Rational `f` with `0 < f ≤ 2`, `b` not integral by facts (integral `b` distributes over the product); so `(-ⅈ)^(1/2) → -(-1)^(3/4)` | — | `Cedar.Rules.negatedMinusOneTower` |
| `(∏ x)^n → ∏ x^n` | Integer `n` by facts; at a zero factor both sides require nonnegative `n`; literal zero exponent handled first | —; negative powers still exclude zero | `Cedar.Rules.distributionDomain`, `Cedar.Rules.distributePower`, `Cedar.Rules.integerDomain` |
| `(x^a)^b → x^(a b)` for `x ≠ 0` | `b` integral, **or** `x` positive real and `a` real | — | `Cedar.Rules.integerTower`, `Cedar.Rules.positiveTower` |
| Same when `x` might vanish | Same branch test (allow nonnegative `x` for real `a`); additionally `a>0` and `b` real, or `a<0` | `N(x)` if `a<0`; otherwise — | `Cedar.Rules.positiveIntegerTower`, `Cedar.Rules.nonnegativeTower`, `Cedar.Rules.towerDomain`, `Cedar.Rules.integerTower`, `Cedar.Rules.guardedRealTower`, `Cedar.Rules.retainedPole` |
| `sqrt(t^2) → t` | Special case: **nonnegative real** `t` proved, not merely real | — | `Cedar.Rules.squareRootSquare` |
| Otherwise keep | Includes unresolved zero powers, inexact roots, oversized folds and unproved branch tests | — | `Cedar.Rules.keep` |

For nonzero `x`, `log(exp(a log x))` differs from `a log x` by an integral
multiple of `2πi`. An integral outer exponent kills the discrepancy. A positive
base and **real** inner exponent avoid it; positivity alone does not. For
`x = exp(1), a = 2πi, b = 1/2` the two sides are `1` and `-1`. Also
`sqrt((-1)(-1)) = 1` but `sqrt(-1) sqrt(-1) = -1`. At zero, multiplying a
real exponent by a positive real preserves its sign; two negative exponents
instead need the lost inner exclusion, as in `(x^(-1))^(-1)`. The nonnegative-base
branch with negative inner exponent uses `guardedRealTower`; the integral
outer branch can use `integerTower` with the same nonzero guard.

**Powers of -1.** With the principal branch `(-1)^r = exp(iπr)`, which
has period 2 in `r` (`Cedar.Rules.minusOnePeriod`). The canonical
representative of a rational power is `(-1)^f` or `-(-1)^f` with
`0 < f < 1`, not `(-1)^r'` with `-1 < r' ≤ 1`: `ⅈ` is `(-1)^(1/2)`, so `-ⅈ`
must be the product `-1·(-1)^(1/2)` that negation and like-term collection
build anyway, and a negative exponent such as `(-1)^(-1/2)` would be a second
form of the same value. The sign joins the rational coefficient, so
`c t + d t` still collects. The forms are unique: distinct `±(-1)^f` with
`0 ≤ f < 1` have distinct values (`Cedar.Rules.minusOneCanonical`). Products
merge by the same-base row (`-1 ≠ 0`, so `cpow_add` holds for any exponents)
and the sum is reduced again: `(-1)^(2/3)·(-1)^(2/3) = (-1)^(4/3) =
-(-1)^(1/3)`, and `ⅈ·ⅈ·ⅈ = -ⅈ`. Towers do not multiply exponents in
general (`Cedar.MustFail.minusOneTower`: `((-1)^2)^(1/2) = 1`), but they do
when the inner exponent `f` lies in `(-1, 1]`: then `log((-1)^f) = iπf` is
inside the principal strip (Mathlib's `cpow_mul`), for every outer exponent.
The endpoint `-1` is excluded (`Cedar.MustFail.minusOneTowerLowerEndpoint`:
`((-1)^(-1))^(1/2) = ⅈ` but `(-1)^(-1/2) = -ⅈ`). The period is not 1
(`Cedar.MustFail.minusOnePeriodNotOne`).

**Negative bases.** For real `y ≥ 0`, `arg(-y) = π`, so `log(-y) = log y +
iπ` and `(-y)^a = y^a (-1)^a` for every `a` on the principal branch
(`Cedar.Rules.negativeBase`; at `y = 0` both sides are `0^a`). Construction
applies it only for nonintegral rational `a`, where the power of -1 reduces;
integer exponents fold or distribute as before, and a symbolic exponent keeps
`(-2)^x` (splitting would only add a node). The sign goes to `(-1)^a`, never
to the result: `(-r)^a = -(r^a)` is false (`Cedar.MustFail.negativeBaseNotNegated`),
the base must be nonpositive (`Cedar.MustFail.negativeBaseNeedsSign`), and
powers still do not distribute over two negative factors
(`Cedar.MustFail.negativeProductSplit`). A complex `x` keeps `(-x)^(1/2)`.
Positive rational bases then take the canonical radical form below, so
`(-12)^(1/2) → 2·3^(1/2)·ⅈ` and `(-2)^(1/2)·(-3)^(1/2) → -6^(1/2)`. Construction does not reduce
cyclotomic relations: `(-1)^(2/3) - (-1)^(1/3) + 1` is zero but stays a sum;
only `ⅈ` (`f = 1/2`) has a basis `{1, ⅈ}` free over the rationals.

**Canonical radicals.** A product of a rational and rational powers of
positive rationals has exactly one form `c ∏ m_f^f`: `c` rational, one factor per
distinct exponent `0 < f < 1`, and integer bases `m_f > 1` that are squarefree
and pairwise coprime. Per prime `p` the exponents add; the integer part joins
`c` (`Cedar.Rules.positiveIntegerPart`), and the fraction in `[0, 1)` picks the
base `p` joins (`Cedar.Rules.positiveProductPower`, `Cedar.Rules.positiveTower`;
denominators by `Cedar.Rules.positiveInversePower`). This is SymPy's and
Mathematica's `Sqrt[12] → 2 Sqrt[3]`, `4^(1/4) → Sqrt[2]`, `Sqrt[2] Sqrt[3] →
Sqrt[6]`, `12^(1/3) → 2^(2/3) 3^(1/3)`. Denominators are rationalized as in SymPy
(`1/√2 → √2/2`, `2^(-1/3) → 2^(2/3)/2`): Mathematica keeps `1/Sqrt[2]` and
`Sqrt[2/3]`, but a rational base or a negative exponent would give a second form
of the same value (`Sqrt[2/3] = Sqrt[6]/3`), and positive exponents keep the
coefficient a plain rational for like-term collection (`√8 + √2 → 3√2`).
Equal exponents merge (`√2·√3 → √6`, as in both systems): keeping them apart
would need prime bases throughout (`√6 → √2·√3`), which neither system prints.
Uniqueness is `Cedar.Rules.radicalUnique`: over distinct primes, `c ∏ p^(e_p)`
with `c ≠ 0` and `0 ≤ e_p < 1` determines `c` and every `e_p`. The tempting wrong
variants fail (`Cedar.MustFail.squareOutOfRoot`, `negativeRadicandFactor`,
`rescaleNeedsPositiveBase`, `inverseNeedsPositiveBase`,
`mergeNeedsPositiveBases`, and `squareRootProduct`): every step needs positive
real bases and the positive root. Symbolic exponents keep their bases
(`12^x` stays, and `2^x·2^(1/2)` merges by the same-base row).

**Factorization budget.** The form is canonical when every numerator and
denominator involved is fully factored. Numbers up to 64 bits always are
(`factor_u64`). Larger ones are divided by the primes below 2^12 until what
remains fits in 64 bits; otherwise the rest is reduced to a perfect-power root
and kept as one atom, and atoms from different numbers are refined by greatest
common divisors so all atoms are pairwise coprime. A remaining atom that hides a
square of a prime above 2^12, like `(p q^2)^(1/2)` with `p q^2` beyond 64 bits and
both primes above 2^12, keeps the square inside: the value is exact,
but `q (p)^(1/2)` built another way is a second node. A coefficient or integer
part beyond the exact budget keeps the power (`2^(20001/2)` stays).

**Budget:** apply the 10,000-bit limit separately to reduced numerator and
denominator. Stop a coefficient
fold on overflow. Roots come from the factorization above (perfect powers beyond
64 bits by `cedar_number_theory::perfect_power`). For a largest component of bit length `k>1`, raising to
absolute index `m` requires at least `m(k-1)+1` bits in that component. Bound
`m` before computing and check the actual size before returning. Intermediate
trial values may exceed the output limit; no huge exponent is blindly expanded.

## Facts on kept nodes

These implications hold **where defined**. They never assert that a guard is
satisfied. No facts rule adds guards. Require finite scalar domains without
shape; normalize membership up `ℕ ⊆ ℤ ⊆ ℚ ⊆ ℝ ⊆ ℂ` using `Cedar.Rules.naturalInteger`,
`Cedar.Rules.rationalInteger` backwards, `Cedar.Rules.rationalReal` and the
real embedding. Missing evidence means
no claim, not a negative result.

| Fact | Sufficient condition | Guard | Lean certificate steps |
|---|---|---|---|
| Sum/product scalar and in common domain | All operands members; use intersection of known memberships | — | `Cedar.Rules.naturalAdd`, `Cedar.Rules.naturalMultiply`, `Cedar.Rules.integerAdd`, `Cedar.Rules.integerMultiply`, `Cedar.Rules.rationalAdd`, `Cedar.Rules.rationalMultiply`, `Cedar.Rules.realAdd`, `Cedar.Rules.realMultiply` |
| Sum weak sign, strict sign, zero | All weakly same sign; strict if any nonzero; zero if both weak signs | — | `Cedar.Rules.sumNonnegative`, `Cedar.Rules.sumNonpositive`, `Cedar.Rules.sumNonzero`, `Cedar.Rules.strictPositive`, `Cedar.Rules.strictNegative`, `Cedar.Rules.bothSigns` |
| Product zero, nonzero, sign | Any zero; all nonzero; signs by negative parity when all signs known, strict if nonzero | — | `Cedar.Rules.zeroProduct`, `Cedar.Rules.productNonzero`, `Cedar.Rules.productSameSign`, `Cedar.Rules.productOppositeSign`, `Cedar.Rules.strictPositive`, `Cedar.Rules.strictNegative` |
| Power scalar complex; integer exponent retains base domain | For possibly negative integers retain at most rational/real/complex memberships, not integer closure | — | `Cedar.Rules.naturalExponent`, `Cedar.Rules.integerExponent`, `Cedar.Rules.naturalPower`, `Cedar.Rules.integerPower`, `Cedar.Rules.rationalIntegerPower`, `Cedar.Rules.realIntegerPower` |
| Power zero / nonzero | Zero base with positive real part of exponent / nonzero base or negative real exponent on its domain | — | `Cedar.Rules.baseZero`, `Cedar.Rules.powerNonzero`, `Cedar.Rules.negativePowerNonzero` |
| Power real nonnegative; positive if also nonzero | Nonnegative real base with real exponent, or real base with even integer exponent | — | `Cedar.Rules.nonnegativePower`, `Cedar.Rules.evenPower`, `Cedar.Rules.strictPositive` |
| Power nonpositive | Nonpositive base, odd integer exponent | — | `Cedar.Rules.oddPower` |
| Zero is natural; nonnegative integer is natural | Proved zero or both required facts | — | `Cedar.Rules.zeroNatural`, `Cedar.Rules.nonnegativeInteger` |
| Propagate pending, pattern, hold markers | Union on arithmetic nodes; avoid combining marked subtrees | — | `Cedar.Rules.markerUnion` |

`equal`, `not_equal`, order relations, `element`, logical connectives,
quantifiers, truth constants, `hold` and `tuple` are kept, with no mathematical
reduction or extra guard (`Cedar.Rules.keep` for scalars; `Cedar.Rules.holdValue` for `id`). Binder and tuple
signatures/guard scoping need confirmation from the kernel/conditions owners.
No inference from attached assumptions is attempted here: rules read
`ctx.facts`, which inside `.assume`'s scoped view already includes the facts
the attached conditions imply (see
[construction and conditions](construction-and-conditions.md)).
