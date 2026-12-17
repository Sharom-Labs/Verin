# Core scalar construction rules

Scope: `cedar-core-functions`, finite complex scalars only. `^` here means
`Power`, `sqrt(t)` means `Power(t, 1/2)`. The elementary-functions crate owns
the separate `Sqrt` name. This is construction, not a decision procedure or a
complete algebraic normal form. See [conditions](construction-and-conditions.md),
[numbers](numbers.md) and [principles](principles.md).

## Meaning and open boundary

For `x ≠ 0` use Mathlib's principal complex power `exp(log(x) a)`, with
`-π < arg(x) ≤ π`. This includes the negative real axis with argument **+π**.
Even if a negative real has a real odd root, this is not a real-root operator:
`(-8)^(1/3)` is `1 + i sqrt(3)`, not `-2`.

At zero, accept strictly positive real exponents and reject negative real
exponents. **Open design question:** is exponent zero an empty product even
at zero, or is this generic function partial there? Mathlib's `Complex.cpow`
returns one at exponent zero, and zero at base zero for *every* nonzero
exponent. Those totalizations are not definedness proofs. Pending a decision,
fail closed at `0^0` and require a nonzero base for `x^0`. This is not a claim
that the natural-number empty product is undefined. A separate decision is
needed on `0^a` for nonreal `a` (extend by continuity when `Re(a)>0`?). Keep
undecided cases intact, without exporting Mathlib's fallback as an answer.

Facts are sufficient conditions, not tests by failure. All inputs must be
defined. Guards already on arguments float up in the kernel. In the tables
`—` means **no additional guard**. `N(x)` means `NotEqual(x, 0)` via
`Construction::require`, omitted on proof, `Undefined` on refutation. `D(t)`
means retain the domain of an erased subtree, as specified below. Lemmas are
Mathlib correspondences, not verified imports or certificates; *unknown*
means the exact theorem name or combined theorem is not known.

## Arithmetic and domains

| Input → result | Required evidence or restriction | Extra guard | Lean / Mathlib |
|---|---|---|---|
| Flatten, permute scalars in sums/products | Associative; only commuting arguments sorted | — | `add_assoc`, `add_comm`, `mul_assoc`, `mul_comm` |
| Remove additive zero / multiplicative one; empty → 0 / 1; singleton → operand | Kernel integer identities; scalar laws | — | `add_zero`, `mul_one`, `Finset.sum_empty`, `Finset.prod_empty` |
| Rational sums/products → reduced rational, denominator one → integer | Exact leaves within budget; integers included | — | `Rat.cast_add`, `Rat.cast_mul`, `Rat.cast_intCast` |
| `c t + d t → (c+d)t` | Equal ordered nonnumeric factors, exact rational coefficients (implicit 1); includes constants | `D(t)` if coefficient vanishes | `add_mul`, `one_mul`, `zero_mul` |
| `0 t → 0` | Finite and erasable, never infinity | `D(t)` | `zero_mul` |
| `x x → x^2`, `x x^a → x^(1+a)` | Plain factor has exponent 1; same restrictions as next rows | As below | `pow_two`, `Complex.cpow_one` |
| `∏ x^a → x^(Σ a)` | Same base and either `x ≠ 0` proved or **all** exponents strictly positive real | — | `Complex.cpow_add` for nonzero base; at zero `Complex.zero_cpow` and `add_pos` |
| Same merge, even with unknown exponents | Some exponent strictly negative real, hence the input already excludes zero | `N(x)` unless sum provably negative (pole remains); zero sum also uses zero-power rule | `Complex.cpow_add` under nonzero hypothesis |
| `x x^(-1) → 1` | Preceding row, including the case of an explicitly vanishing sum | `N(x)`, `D(x)` on erasure | `mul_inv_cancel₀`, `Complex.cpow_neg_one` |
| Other powers of a possibly zero base | Keep unknown powers as whole factors; identical whole factors may square | — | `pow_two`; no exponent addition across undecided domains |
| `D(t)` on dropping a subtree | Visit shared nodes once. Numbers/symbols are total; recurse through sums, products and both power arguments. A power with nonzero base or positive real exponent adds nothing. For nonpositive real exponent require nonzero base. Veto erasure for unclassified powers or foreign calls. | Union of all such `N(base)`; commit only after entire check succeeds | unknown (Cedar partiality) |

For example `0 (1 + x^(-1))` becomes guarded zero. `0 x^a` stays intact for
unknown `x,a`: a blanket `x ≠ 0` would lose the valid point `(0,1)`. Likewise
one cannot justify combining arbitrary exponents just by looking at their
sum: `-1 + 2` is positive but the original product has a pole at zero.
A rational coefficient remains separate from powers, e.g. `2 sqrt(2)`, so
like terms still have matching keys.

## Powers

| Input → result | Required evidence or restriction | Extra guard | Lean / Mathlib |
|---|---|---|---|
| `x^1 → x` | Exact one | — | `Complex.cpow_one` |
| `0^a → 0` | Positive real `a` | `D(base), D(a)` | `Complex.zero_cpow` |
| `0^a → Undefined` | Nonpositive real `a`, including provisional zero case | Failed `N(0)` | unknown (reject totalization) |
| `x^0 → 1` | Zero exponent, base not refuted | `N(x), D(x), D(exponent)` | `Complex.cpow_zero` restricted |
| `1^a → 1` | Exact one, even complex exponent | `D(a)` | `Complex.one_cpow` |
| `r^n → rational` | Nonzero rational `r`, exact integer `n`, budget below; `(-1)^n` by parity | — | `Complex.cpow_intCast`, `zpow_neg`, `Rat.cast_pow` |
| `r^(p/q) → s^p` | Positive rational `r`, reduced `q>1`, numerator and denominator both perfect q-th powers; `s>0`, `s^q=r` | — | unknown (real logarithm of positive root, then integer power) |
| `(∏ x)^n → ∏ x^n` | Integer `n` by facts; at a zero factor both sides require positive `n`; literal zero exponent handled first | —; negative powers still exclude zero | `mul_zpow`, `Complex.cpow_intCast` |
| `(x^a)^b → x^(a b)` for `x ≠ 0` | `b` integral, **or** `x` positive real and `a` real | — | `Complex.cpow_mul_intCast` for integral outer power; other case unknown |
| Same when `x` might vanish | Same branch test (allow nonnegative `x` for real `a`); additionally `a>0` and `b` real, or `a<0` | `N(x)` if `a<0`; otherwise — | As above plus `Complex.zero_cpow`, `mul_pos`; combined theorem unknown |
| `sqrt(t^2) → t` | Special case: **nonnegative real** `t` proved, not merely real | — | `Real.sqrt_sq` with complex coercion (bridge unknown) |
| Otherwise keep | Includes unresolved zero powers, inexact roots, oversized folds and unproved branch tests | — | reflexivity |

For nonzero `x`, `log(exp(a log x))` differs from `a log x` by an integral
multiple of `2πi`. An integral outer exponent kills the discrepancy. A positive
base and **real** inner exponent avoid it; positivity alone does not. For
`x = exp(1), a = 2πi, b = 1/2` the two sides are `1` and `-1`. Also
`sqrt((-1)(-1)) = 1` but `sqrt(-1) sqrt(-1) = -1`. At zero, multiplying a
real exponent by a positive real preserves its sign; two negative exponents
instead need the lost inner exclusion, as in `(x^(-1))^(-1)`.

**Budget:** apply the 10,000-bit limit separately to reduced numerator and
denominator (open question: per component or combined?). Stop a coefficient
fold on overflow. Exact root search builds positive integer roots bit by bit,
checking equality. For a largest component of bit length `k>1`, raising to
absolute index `m` requires at least `m(k-1)+1` bits in that component. Bound
`m` before computing and check the actual size before returning. Intermediate
trial values may exceed the output limit; no huge exponent is blindly expanded.

## Facts on kept nodes

These implications hold **where defined**. They never assert that a guard is
satisfied. No facts rule adds guards. Require finite scalar domains without
shape; normalize membership up `ℕ ⊆ ℤ ⊆ ℚ ⊆ ℝ ⊆ ℂ`. Missing evidence means
no claim, not a negative result.

| Fact | Sufficient condition | Guard | Lean / Mathlib |
|---|---|---|---|
| Sum/product scalar and in common domain | All operands members; use intersection of known memberships | — | `add_mem`, `mul_mem` (coercions unknown) |
| Sum weak sign, strict sign, zero | All weakly same sign; strict if any nonzero; zero if both weak signs | — | `add_nonneg`, `add_nonpos`, `add_pos_of_pos_of_nonneg`, `le_antisymm` |
| Product zero, nonzero, sign | Any zero; all nonzero; signs by negative parity when all signs known, strict if nonzero | — | `zero_mul`, `mul_ne_zero`, `mul_nonneg`, `mul_nonpos_of_nonpos_of_nonneg` |
| Power scalar complex; integer exponent retains base domain | For possibly negative integers retain at most rational/real/complex memberships, not integer closure | — | `pow_mem`, `zpow_mem` (coercions unknown) |
| Power zero / nonzero | Zero base with positive exponent / nonzero base or negative real exponent on its domain | — | `Complex.zero_cpow`, `Complex.cpow_ne_zero_iff` |
| Power real nonnegative; positive if also nonzero | Nonnegative real base with real exponent, or real base with even integer exponent | — | `Real.rpow_nonneg`, `Even.zpow_nonneg` (complex bridge unknown) |
| Power nonpositive | Nonpositive base, odd integer exponent | — | unknown |
| Zero is natural; nonnegative integer is natural | Proved zero or both required facts | — | unknown |
| Propagate pending, pattern, hold markers | Union on arithmetic nodes; avoid combining marked subtrees | — | unknown (representation only) |

`equal`, `not_equal`, order relations, `element`, logical connectives,
quantifiers, truth constants, `hold` and `tuple` are kept, with no mathematical
reduction or extra guard (reflexivity; hold denotes `id`). Binder and tuple
signatures/guard scoping need confirmation from the kernel/conditions owners.
No inference from attached assumptions is attempted here: `Construction`
provides stripped arguments, not a view of the active assumptions.
