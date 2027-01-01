# Checker extraction (proposed 2026-12-17)

See the [code-derived trust inventory](trust-inventory.md) for exact evidence by operation and certificate kind, including the remaining trusted adapters.

**Staged plan.** Stage 1, [Stage 2a](#stage-2a-as-built-numbers-only-matrices) and [Stage 2b](#stage-2b-as-built-exact-evaluation-of-closed-claims) are implemented. The inventory and risks below describe the original baseline. This is the plan for extracting the exact checkers in
`crates/checking` into Lean with Aeneas and proving them sound. Afterwards
`verin_proved` means "checked by code proved correct in Lean", not "checked by
trusted Rust". The plan builds on the four existing extraction targets
(`just extract-arithmetic`, `extract-elementary`, `extract-polynomials`, and
`extract-lean-translation`) and follows their rules
([architecture](architecture.md#verification-friendly-code)).

Line numbers are for `main` at `51b694f`. Paths are relative to
`crates/checking/src/` unless they say otherwise.

## Soundness bugs found while planning

These were found by reading the code. Nothing was built or run, so each one
still needs a failing test before its fix. "Traced" means the code path was
followed line by line. "Likely" means the bug depends on a construction
behavior that has not been confirmed by running it. Stage 0 below fixes all of
them before any extraction starts.

**B1. Identically zero denominators and guards are accepted. Traced. Severity: high.**

- *Where:* `polynomial/mod.rs`, `exact_identity` (`:331`) and `zeros` (`:396`).
- *Cause:* when a sub-expression reads as the zero polynomial (it is zero but
  not expanded), a negative power of it gives the reading denominator `0` and
  pushes `0` onto the nonzero list (`reading.rs:189-196`). Both cross products
  are then `0`, so `cross_left == cross_right`. `zeros` keeps only polynomials
  with `!p.is_constant()`, and `is_constant()` is true for the zero
  polynomial (`arithmetic.rs:87`), so the obligation "0 ≠ 0" disappears.
  `euler.rs:470` checks `is_zero()` and is safe.
- *Input:* `D = (x+1)^2 - x^2 - 2*x - 1` and `E = (x+2)^2 - x^2 - 4*x - 4`.
  Construction only collects like terms, so both stay unexpanded.
  - An `expansion` certificate with payload `[x, x*E/D]` gives
    `verin_proved`, although the right side is undefined everywhere.
  - The same holds for the `simplify(x) = x*E/D` checker (`mod.rs:162`), for
    `expand`/`factor`/`cancel`/`together`, and for `x` against
    `x.assume((x+1)^2 - x^2 - 2*x - 1 != 0)`: that guard's difference reads
    as `0` and is dropped.
- *Also affected:* `same_rational_function` (`:226`). Its contract has no
  domain, but a `0/0` side matches anything. Through
  `antiderivative.rs:143` this gives a false antiderivative (B14).
  Gröbner, `degree`, `gcd`, `resultant`, and `pseudo_remainder` read through
  `Atoms::polynomial`, which rejects zero denominators, so they are not
  affected.
- *Fix:* return `false` when any denominator, nonzero obligation, or guard
  difference is the zero polynomial.

**B2. The definedness of atoms that appear only in one side's guards is ignored. Traced. Severity: medium.**

- *Where:* `exact_identity` compares atom sets of the *values* only (`:336-343`).
- *Cause:* an atom that appears only in an unshared `a ≠ b` guard can cancel
  out of the guard's reading. Its own domain (`log y` needs `y ≠ 0`) is then
  never compared.
- *Input:* `1/x` against `(1/x).assume(x*(log(y)+1) - x*log(y) != 0)`. The
  guard reads as `x`, so both sides have zero set `{x = 0}`, which gives
  `verin_proved`. But the right side is undefined at `y = 0`, because a
  relation with an undefined side is False (`truth.rs:93`).
- *Fix:* require every atom of every guard to be an atom of both values, or
  emit the atom's own definedness as an obligation.

**B3. Declared functions count as closed values. Traced. Severity: high.**

- *Where:* `points.rs:107-110` leaves declared functions out of `symbols`. A
  claim whose only free content is `f(...)` therefore takes the closed-claim
  path, with one attempt, and gets `verin_proved` from one *random
  polynomial sample* of `f` (`undefined.rs:57`).
- *Cause:* integer-valued codomains are sampled as one constant
  (`undefined.rs:99-101`).
- *Input:* `f` declared in `Functions(Integers, Integers)`. Both
  `check_claim(f(0) = f(1))` and `simplify(f(0) - f(1)) = 0` give
  `verin_proved`.
- *Also in calculus*: `limits/mod.rs:154,162` uses
  the same `symbols()`, so a sampled cubic decides `g`. Let
  `N = g(4x) - 4g(3x) + 6g(2x) - 4g(x) + g(0)`, which is zero for every cubic.
  - `limit((N + x^4)/x^4, x, 0) = 1` gives `verin_proved`; for `g(t) = t^4`
    the true value is 25.
  - `series_expansion(N, x, 0, 4)` with all coefficients zero also gives
    `verin_proved`.
- *Fix:* return `verin_proved` at `sampling.rs:104` only when the roots apply
  no declared function, and do the same in `limits`.

**B4. `convert_units` multiplies exponents through non-unit atoms. Traced. Severity: medium.**

- *Where:* `crates/units/src/certify.rs:150-170`. `Power(base, q)` recurses
  into `base` with the exponents multiplied, and `Multiply` is split under a
  fractional power.
- *Input:* `convert_units(sqrt(x^2)*km, m) = 1000*x*m` and
  `sqrt(x*y)*m → sqrt(x)*sqrt(y)*m` both give `verin_proved`. Both are false
  for negative `x`, or for `x = y = -1`.
- *Fix:* allow a non-integer combined exponent only on unit and π keys and on
  positive atoms.

**B5. Integer power with exponent `i64::MIN`. Traced. Release builds only.**

- *Where:* `gaussian.rs:133` uses `exponent.abs()`, which wraps in release
  (the workspace profiles do not set `overflow-checks`). The loop at `:142` is
  then empty and returns `1`. `boxes.rs` has the same pattern.
- *Input:* `check_claim(2^(-9223372036854775808) = 1)` gives `verin_proved`.
- *Fix:* use `unsigned_abs`, or compare against `-64..=64` before taking the
  absolute value.

**B6. `solve` claimed more than it checked. Fixed; original findings below.**

- Only listed elements are checked; completeness is checked only for one
  complex unknown and one finite set (`solutions.rs:287`). Example: with `x`
  declared real, `solve(x^2 - 1, x) = {1}` gives `verin_proved`.
- Set parts that are not `FiniteSet` or `ImageSet` are skipped and the level
  stays `verin_proved` (`:87-90`). Example: equations `x - 5`, result
  `Interval(0, 1)`.
- *Likely* (it depends on construction keeping the forms):
  - Pairwise-equal members pass the completeness count. Example:
    `solve(x^2 - 6*x + 7, x) = {3 + sqrt(2), (1 + sqrt(2))^2 - sqrt(2)}`,
    with `3 - sqrt(2)` missing.
  - `is_zero` drops guards on a zero residual (`:385`).
  - Ideal membership tests only the numerator (`:258`), so a residual whose
    denominator vanishes on the case's variety passes.

**B7. An unevaluated `limit` result is accepted whatever its arguments. Traced.**

- *Where:* `limits/mod.rs:146` returns `verin_proved` when the result is any
  `limit(...)` call.
- *Input:* `limit(sin(x)/x, x, 0)` answered by `limit(cos(x), x, 7)`.
- *Fix:* require the arguments to be exactly the problem's.

**B8. Large exponents become atoms that hide the variable. Traced. Severity: high.**

- *Cause:* `Power(e, n)` with `|n| > 4096` is an opaque atom (`reading.rs:221-231`
  and `:47-52`), even when `e` contains the variable. `degree.rs` and
  `InVariable` (`variable.rs:29`) read "the variable is not an atom" as "the
  variable does not occur".
- *Inputs:* all of these give `verin_proved`:
  - `degree(x^5000, [x]) = 0`. The true answer 5000 is *refuted*;
  - `pseudo_remainder(x^5000, x - 1, x) = x^5000`;
  - `resultant(x^5000 + 1, x - 1, x) = x^5000 + 1`;
  - `discriminant(x^5000 + x, x) = 1`;
  - the same for `subresultants`.
- *Fix:* an atom whose subtree mentions a listed variable makes these
  checkers return "not decided".

**B9. Certificate claims are not bound to payloads. Traced.**

- *Where:* `check_certificate` (`mod.rs:373-387`) sends every kind except
  `rewrite_chain` to a payload-only checker. None of them compares
  `certificate.claim` with the payload: `expansion`, `factorization`,
  `gcd_cofactors`, `degree`, `resultant`, `discriminant`,
  `pseudo_division`, `subresultant_sequence`, Gröbner (basis, reduction,
  and membership), `root_isolation`, `algebraic_value`, all 14 matrix kinds,
  `solution_set`, `lifted_definitions`, `derivative`, `jacobian`,
  `antiderivative`, and `limit`. Only `rewrite_chain`
  (`certificate/mod.rs:151`), `series_expansion` (`series.rs:152`), and the
  obstruction (`obstruction.rs:106`) bind them.
- *Input:* a `Certificate` built by a caller or read from bytes that pairs
  the claim `1 = 2` with the valid payload `[x, x]` gives `verin_proved`.
- *Fix:* recompute the claim from the payload and compare.

**B10. Determinant of a non-square matrix. Traced. Severity: low.**

`check_determinant` (`matrices/mod.rs:318`) never checks squareness, and
`row_reduce` returns 0 for non-square input. A `determinant` certificate for a
2×3 matrix with value 0 gives `verin_proved`.

**B11. The domain of result-only atoms is unchecked in `variable::decide`. Likely.**

- *Where:* `variable.rs:116-134` reads the result through atoms that include
  the result's own atoms.
- *Input:* a result `R + log(y)*D`, with `D` an unexpanded zero, reads as `R`
  and gives `verin_proved`, although it is undefined at `y = 0`. `gcd` and
  `degree` read the same way.
- This depends on construction keeping `log(y)*D` unexpanded.

**B12. Unchecked `u32` exponent sums. Suspected; likely unreachable.**

`groebner/terms.rs:108,125` and `arithmetic.rs:347` add exponents without a
check, so they wrap in release. Aeneas turns these into proof obligations
anyway.

**B13. The Taylor constant shortcut assumes continuity. Traced. `verin_proved` likely.**

- *Where:* `derivatives/taylor.rs:176-184` returns a constant jet whenever
  every argument jet has zero derivatives up to the order. It exempts only
  branch-cut functions (`has_cut`, `:333`), and `sign` (`Component::Sign`) is
  not exempt.
- *Input:* `limit(1 + sign(x^8), x, 0) = 1` (the true value is 2).
  - The jet of `x^8` at order 6 is zero, so the jet of `sign` is the constant
    `sign(0) = 0`.
  - `limits/jets.rs:66-76` turns zero-radius boxes back into exact values.
    The result is `verin_proved` if `sign`'s enclosure at exactly 0 has zero
    radius, and a wrong `numerically_checked` otherwise.
- *Fix:* take the shortcut only for functions known to be analytic (or
  locally Lipschitz) at the point.

**B14. Antiderivative through an introduced reciprocal of zero. Traced (reading); construction step likely.**

- *Where:* `antiderivative.rs:121-143` differentiates with the *engine*'s
  `derivative`. The variable-exponent power rule
  (`crates/calculus/src/derivative/rules.rs:85`) emits `base^(-1)`.
- *Input:* with `D = (x+1)^3 - x^3 - 3*x^2 - 3*x - 1` (zero, unexpanded) and
  `x` positive, the claim `integrate(1, x) = D^x` gives `verin_proved`.
  - The derivative `D^x·(log D + x·D′·D^(-1))` reads as `0/0` (B1), so
    `same_rational_function` returns true.
  - But `F = 0^x = 0` for `x > 0`, so `F′ = 0 ≠ 1`.
- This is the non-vacuous instance of B1 in calculus. With `D^(-1)` already
  in `F`, `F` is defined nowhere and the claim holds vacuously.

## Third review: full claims, not just formal identities (R1–R6)

- **R1 — Degrees over the actual coefficients.** Formal atoms can be
  related: `c = (1 + √2)^2 - 3 - 2√2` reads as `t² - 2` in the atom
  `t = √2`, but is zero. Thus `x + c·x⁵` has degree one. Degree,
  pseudo-remainder, resultant, discriminant and subresultant checkers
  require evidence that the relevant leading coefficients are nonzero
  as values, not just as formal polynomials in atoms. The engine reduces
  each rational root generator by its own relation `tᴸ = q` (including
  `I² = -1`) before computing degrees. This is not a number-field
  presentation: relations between different roots, such as
  `√6 = √2·√3`, are not used. If reduction changes a computed
  subresultant's degree or removes it, the engine declines that sequence.
- **R2 — Normalized gcd.** Divisibility and coprime cofactors identify a
  gcd only up to a unit over the coefficient field. For example, neither
  `5` for `gcd(6, 4)` nor `-x` for `gcd(x, x)` is normalized. Check
  integral Gaussian contents after clearing the input denominators,
  coprime cofactor contents, and the leading coefficient's canonical
  quadrant. A Lean divisibility/Bézout statement alone does not establish
  normalization.
- **R3 — Factorization and cancellation structure.** Multiplying back
  does not establish that a factorization is complete or that a fraction
  is in lowest terms. For instance, `x² - 1` is not an irreducible factor
  and `(x² - 1)/(x - 1)` is not cancelled. Require primitive integer
  factors, a replayable irreducibility check in one symbol, and a
  square-free check for multivariate factors; for cancellation require
  coprime numerator and denominator as well as the original domain.
  An exact identity without the additional evidence is inconclusive.
  In particular `sin(x)` is not treated as an independent symbol in these
  tests. An identity-only Lean statement cannot upgrade a partial check.
- **R4 — Conversion to the requested unit.** Equal scale and dimension
  alone would accept `1 km` as the result of conversion to meters.
  Check the result against the actual target unit factors, allowing the
  remaining coefficient to use coherent, scale-one SI units to express
  quantities in terms of their numeric values.
- **R5 — Rational Gröbner basis normalization.** A basis of the same
  ideal need not be the requested normalized basis. For example,
  `x - 1/2` is not the primitive integer form `2x - 1`. Check integer
  coefficients, content one and positive leading coefficient; the Lean
  adapter also refuses a non-normalized rational basis.
- **R6 — Reflexivity needs a defined side.** `1/c = 1/c` with `c` the
  unexpanded zero from R1 does not establish an equality of values.
  The reflexive shortcut requires a witness that the common expression
  is defined at some point; otherwise the checker does not prove it by
  reflexivity.
  Lean's acceptance needs the same. An equation of partial values is stated
  as `(L ↔ R) ∧ (L → left = right)`, which also holds if `L` and `R` are
  false, and an implication holds if its premise is. The claim is raised to
  `LeanCertified` only with a sample point that satisfies the premise and
  the declared domains, and at which a side has a value (or has no
  condition). If no such point is found, the claim keeps its lower level;
  it is not refuted.
  The other kinds ask for what their theorems leave out. A limit and an
  expansion need numbers of the declared domain on the way to the point. A
  listed solution has to lie in the declared domain of its unknown. An
  antiderivative needs a neighborhood in which the integrand and the answer
  have values, because its guards and denominators are premises. Theorems on
  roots, Gröbner bases, and polynomial gcds are closed and have no premise.

## What changes for `verin_proved`

Today a `verin_proved` verdict trusts every line between the expression DAG and
the `true` that a checker returns:

- the atom collection;
- the readings into reference polynomials;
- the reference polynomial and Gaussian arithmetic;
- the exact evaluator;
- the decision logic;
- in several checkers, engine operations called through `ctx.call_named`
  (`expand`, `cancel`, `derivative`, `gcd`, `is_in_ideal`, and others; see the
  inventory).

After this plan, the parts fall into three groups:

- **Proved (extracted): a checker core per checker.** A core is a pure,
  monomorphic function from plain data to a verdict. The data are a small
  expression tree with atom IDs, sparse polynomials, and matrices of Gaussian
  rationals. Its Lean theorem says that the verdict implies the claim under
  Mathlib semantics.
- **Trusted, small, and stated: an adapter per checker.** The adapter reads the
  expression DAG through `Ctx` into that plain data under a written contract,
  as the translation's adapter already does: it names atoms by ID, attests
  exact literals and sign facts, and never decides anything. The rest of the
  usual base is also trusted: Lean's kernel, Charon and Aeneas, and the `STD`
  glue in `just/extract_*.py`.
- **Not trusted at all.** This covers the operation that produced the result,
  and every fast path that only *proposes* an answer, such as a candidate root
  or a candidate certificate that a proved core then re-checks.

`verin_proved` is granted only when a proved core says yes. No engine operation
may sit on a `verin_proved` path. Code that calls `ctx.call_named` gets
`numerically_checked` at best, or it is replaced by a core.

### Transition (open question)

Each `Checks` entry gains a `verified: bool`. Until a checker's core is
extracted, the options are:

- **(a)** It keeps `verin_proved`, and the evidence trace lists the trusted
  Rust components, so the remaining trust stays visible and shrinks incrementally.
- **(b)** It is reported as `numerically_checked` until its core lands.

**Proposed: (a) for checkers whose Stage 0 audit is clean, (b) for paths that
call engine operations.** This needs approval because it changes what users see.

## The adapter/core split, as the translation did it

`verin-lean::translation` is the template
([architecture](architecture.md#expression-translation-as-built)):

- `translation::core` is a pure tree transformation over `Items`/`Kind` with
  atom IDs.
- The adapter in `verin-checking` reads handles, facts, and literals.
- `Verin.Verified.Translation.Semantics` gives the Aeneas types a meaning:
  `Env` maps literal IDs to `ℚ` and symbol IDs to real or complex values.
  `sourceValue`, `sourceDefined`, and `sourceDenotation` give each tree a
  partial value, with `Verin.Rules.PowerDefined` and the pole conditions for
  `log` and `tan`.
- `Preservation.lean` proves the core.

Checker cores reuse this, so the checkers and the Lean replay share one
denotation and one adapter contract:

1. **One input tree.** Checker cores take `translation::core::Expr` and
   `Condition`, built by the same adapter, extended with one node,
   `Kind::Atom(usize)`: an opaque subterm (`f(t)`, `sqrt(x)`, a call that has
   no translation) that the core treats as an independent variable. Its
   meaning is `Env.atom : Usize → Option ℂ`, a *partial* value. Making atoms
   partial in the semantics is what forces the cores to track atom
   definedness; bug B2 below is exactly a place where the Rust code forgets
   to.
2. **Literals by side table.** The core receives the exact `Rational` of each
   literal ID in a `Vec<Rational>` indexed by ID, so it can compute with
   literals while the semantics still names them.
3. **One denotation.** Checker theorems are stated against
   `sourceDenotation env e guards : Option ℂ`, with principal `Complex.log` and
   `cpow`, Verin's `PowerDefined` (so `0^(negative)` has no value, unlike
   Mathlib's total `cpow`), and the declared sorts of symbols. Claims are
   compared as *partial values*: both sides undefined at the same points, and
   equal where defined.
4. **Plain data inside the core.** The core uses no `Ctx`, no `IdMap`/`IdSet`
   (hash maps), no `BTreeMap`, no closures, no trait objects, no iterator
   chains, and no recursion through `Ctx::view`. Structural recursion over the
   boxed tree is fine, since the translation core does it. Maps become sorted
   `Vec<(key, value)>` with a lookup or merge written as one loop. The rules
   learned so far still apply: no early exit from an inner loop, at most one
   loop with `?` per function, `resize` instead of `truncate`/`pop`, explicit
   matches on `Ordering`, and no locals named like a module.
5. **Interruption stays abstract.** `Run::check` remains the opaque checkpoint
   it already is in the arithmetic model. Theorems are partial (`OnOk`): an
   interrupted or over-limit check returns "not decided", never "proved".
6. **Proposals outside, checks inside.** Searches stay native and unverified:
   exact root extraction, pivot choice, sample points, and Euler-coordinate
   collection order. They hand candidates to the core, which checks them by
   multiplication or substitution. This is the same pattern as
   `multiply_schoolbook` as the reference for the fast products.

A new extraction target, `just extract-checking` (`just/extract_checking.py`,
following `extract_lean_translation.py`), starts from `crate::core::*` in
`verin-checking`. It links the arithmetic, polynomial, and translation models
the way `extract_polynomials.py` links arithmetic: drop the re-extracted
dependencies and resolve them at the root. The output goes to
`lean/Verin/Extracted/Checking/Model.lean`, with proofs in
`lean/Verin/Verified/Checking/`.

## Shared trust roots

Every exact checker rests on some of these. Extracting them first unlocks the
rest.

| Root | File | What it is | Aeneas obstacles | Restructuring |
|---|---|---|---|---|
| Gaussian rationals | `checkers/gaussian.rs` (231 lines) | `a + b i` over `Rational`: add, multiply, divide, reciprocal, integer power, principal rational power with exact roots | `i64::abs` (wraps on `i64::MIN`, bug B5), `checked_pow` on `i128`, `Option` chains, `?` inside the power loop | Plain struct over the extracted `Rational`. Split `power` into a verified integer-power loop (`unsigned_abs` is opaque in Aeneas, so use explicit `u64` arithmetic) and a native root *search*. The search proposes `r`; the core accepts only if `r^q = |x|` exactly, `r > 0`, and the branch rule holds (real positive base, or `q = 2` with a negative base) |
| Reference polynomial | `checkers/polynomial/arithmetic.rs` (373) | Sparse multivariate polynomial over Gaussian rationals in a `BTreeMap<Vec<u32>, Gaussian>`, with schoolbook product and one-divisor lexicographic division | `BTreeMap` (no Aeneas model), `last_key_value`, `zip`/`map`/`collect::<Option<_>>`, `u32::MAX` folds | Replace with the extracted multivariate core. A Gaussian polynomial is a pair `(re, im)` of `MultivariateRationalPolynomial` in lexicographic order (`verin_polynomials::multivariate::rational::core`, already extracted, contracts in `Verin.Verified.Poly.Multivariate`). `(a+bi)(c+di)` is four extracted products and two sums. Division by one divisor reuses the ordered division routine, whose trace already proves multiply-back and a reduced remainder. Once both are proved, independence from `verin-polynomials` is no longer a safety argument, so sharing the code costs nothing |
| Readings | `checkers/polynomial/reading.rs` (288) | Expression → `numerator / denominator` plus a list of polynomials that must be nonzero | `IdMap`/`IdSet` atom index, `Vec::pop` worklist, recursion through `ctx.view` | The adapter collects atoms (a sorted `Vec` of handles, IDs by position) and builds the tree. The core reads the tree by structural recursion into the pair-of-polynomials form. Every zero test (`is_constant` and the like) must reject the zero polynomial; see B1 |
| Exact evaluator | `checkers/evaluate.rs` (356), `truth.rs` (242), `undefined.rs` (231), `piecewise.rs` (107), `sampling.rs` (155) | Value of an expression at a Gaussian point, or `Undefined`; truth of conditions; the no-symbol `verin_proved` rule (`sampling.rs:104`) | Memo `IdMap` (`evaluate.rs:49`), mutual recursion `compute`/`call`/`truth`/`piecewise`/`application` through `Ctx`, the `impl FnMut` property (`sampling.rs:54`), registry hook function pointers for enclosures (`enclosures.rs:115,143`), `as_chunks`, `sort_by(ctx.compare)` | Split the exact path (Gaussian only, structural recursion over the tree, no memo, since the adapter's tree is already shared) from the box path. Only the exact path can grant `verin_proved`: track `used_boxes` and count `Holds` as exact only when no box decided a guard, a piecewise branch, or a comparison (today a box can decide `pi > 3` and the exact comparison afterwards still counts; see Risks). Defunctionalize the property closure into `enum Property { Equation, Assume, Step, Matrix(..) }` with one `eval_property`. Declared-function samples are not exact values (B3) |
| Gauss-Jordan | `checkers/matrices/arithmetic.rs` (133) | Row reduction with pivot search, determinant, and multiplication of point matrices over Gaussian rationals | `Vec::swap`, iterator `find`/`zip`/`all`, nested `Vec<Vec<_>>` indexing | Flat row-major `Vec<Gaussian>` with `(rows, columns)`, one loop per helper, swaps as explicit index moves |

## Inventory

Every path that can return `VerinProved`. "Engine" marks a path that calls an
engine operation and so trusts code outside the checker.

### Framework and closed claims (`checkers/mod.rs`, `sampling.rs`, `evaluate.rs`)

| Path | Decides | Entry | Builds on | Blockers, then restructuring |
|---|---|---|---|---|
| Structural `e = e` | trivially true | `mod.rs:157` (`simplify`), `:224` (`replace_matching`), `:310` (`check_claim`); `polynomial/mod.rs:204` | handle equality (kernel hash-consing) | none; the core receives "same atom ID" from the adapter. This is sound for equal *partial* values (`u = u` holds even for an undefined `u`). Note that `truth()` calls a relation with an undefined side False, so the claim semantics must be stated as partial-value equality |
| Closed claim, one exact point | no free symbols, so one exact evaluation decides | `sampling.rs:51` `check_at_points`, verdict at `:104`; used by `check_simplify` `:150`, `check_assume` `:182`, `check_claim` `:292`, `check_step` `:327`, and every matrix checker | Gaussian, exact evaluator, `truth`, `piecewise`, `undefined` (declared-function samples); `Rational` (extracted) | `impl FnMut` property → `enum Property`; memo `IdMap` → tree from the adapter; recursion through `Ctx` → structural; box pass mixed in (see Risks); declared functions treated as closed (B3) |
| `check_step` Euler shortcut | step equals output with equal domains, unconditionally | `mod.rs:328` → `polynomial/euler.rs:549` | Euler core | see Euler below; ignoring the step's conditions is sound (an unconditional equality implies the conditional one) |
| `rewrite_chain` exact ending | the identity header (bound to the claim at `certificate/mod.rs:151`) is an exact identity | `mod.rs:373`, `:404`, `:422` | identity core; Euler only when every step was exact | Inherits B1. Inconsistency: `simplify` accepts `euler::identity` without steps, while certificates require `exact_steps`. Harmless, but pick one rule |

### Matrices (`checkers/matrices/`), numbers only

All of these reach `verin_proved` only through the closed-claim rule: the entries
contain no symbols, and they are evaluated exactly to Gaussian rationals
(`matrix_at`, `mod.rs:155`). With symbols they are `numerically_checked`.

| Operation | Decides over ℚ(i) | Entry |
|---|---|---|
| `determinant` | `det A = v` by Gauss-Jordan (`arithmetic.rs:85`) | `mod.rs:299` (no squareness check, B10) |
| `inverse` | `A·R = I` | `mod.rs:323` |
| `linear_solve` | `A·X = B` (a solution, not uniqueness) | `mod.rs:346` |
| `row_reduce`, `rank`, `pivot_columns` | equal to Gauss-Jordan's rref, pivot count, or pivot list | `mod.rs:374`, `:400`, `:422` |
| `null_space` | `A v = 0` for each vector, the vectors are independent, and their count is the nullity | `mod.rs:457` |
| `characteristic_polynomial` | never `verin_proved`: `t` is a symbol | `mod.rs:510` |
| `matrix_power`, `is_nilpotent` | repeated product (and inverse for k < 0); `cond ↔ A^n = 0` | `power.rs`, `nilpotent.rs` |
| `cofactor`, `cofactor_matrix`, `adjugate` | each entry is the signed minor determinant | `cofactors.rs` |
| `echelon_form`, `row_space`, `column_space`, transforms | echelon shape plus equal rref; pivot columns; `T A = R` with `T` invertible | `spaces.rs`, `mod.rs:606` |
| certificates (14 kinds) | the same checks on the payload; **`certificate.claim` is never read** (B9) | `mod.rs:556` |

Builds on: Gaussian and `Rational` only. Blockers: closures passed to
`run_check` (`mod.rs:247`), `Vec<Vec<_>>`, `Vec::swap`, and iterator chains.
Restructure as in the Gauss-Jordan root.

### Solutions (`checkers/solutions.rs`), extracted

**One meaning of a proved answer.** A `solve` result or a bound
`solution_set` certificate gets `verin_proved` only for equality of sets.
`Verin.Verified.Checking.Solutions.solve_sound` in
`lean/Verin/Verified/Checking/Solutions/Solve.lean` proves for the actual
`core/solutions.rs::solve` call, with no polynomial dictionary hypothesis:

- each listed expression denotes a number;
- the finite set of those values is exactly
  `{z : ℂ | sourceDenotation (atRoot env z) e = some 0}`.

The right side requires **definedness**, not equality wherever both sides
happen to exist. No root multiplicity or ordering is part of the answer.
The theorem is partial correctness of a successful check; it does not say
that search finds every certificate.

**Completeness certificate.** `checkers/solutions/witness.rs` takes a
rational polynomial candidate and runs extended Euclid on
`verin_polynomials::RationalPolynomial`. It proposes six constant-first
coefficient sequences `p,g,a,b,s,t`. The extracted checker rebuilds them
from rational literal slots. `horner_sound` proves that the same fold gives
the expression tree, polynomial, formal derivative and, for `p,g` with
checked nonzero last coefficient, exact degree. Its recurrence on `c+X·q`
is `q+X·q′`, independent of the derivative used by search.

`count_sound` checks the original equation against the Horner expression
with Stage 3 `expand_sound` (including domains), then instantiates Stage
4b `gcd_cofactors_spec` with the concrete Gaussian polynomial ring. Equality
is subtraction and the proved zero test. It requires **all three** identities
`p=g·a`, `p′=g·b`, `s·p+t·p′=g`. The last rules out a merely common divisor;
no monic convention or engine gcd is trusted. This uses the same Bézout
criterion as the factor/cancel work, but needs the full repeated factor,
not just a yes/no coprimality test. `distinct_count` in `Roots.lean` proves
that at each root of multiplicity m, g has multiplicity exactly m−1:
divisibility gives the upper bound via the derivative, Bézout the lower.
There are no other roots of g. Since both polynomials split over ℂ, the
number of distinct roots is `natDegree p − natDegree g`. This also handles
nonzero constants with empty answers. A shorter list refutes the answer.

`members_sound` uses Stage 2b exact evaluation for each member and the
substituted residual, and checks every pair by a nonzero **exact difference**.
Distinct handles or separated boxes are not enough. The verified cardinality
and inclusion now imply equality. Neither a successful membership check
alone nor the untrusted Euclidean search can return a proof.

**Other answers: solutions verified, completeness unchecked.** The same
simultaneous substitution walks both children, guards and selections of the
closed tree. Unlike sequential lifted definitions, the replacements see the
original environment (`substitute_sound`). For symbolic residuals, the
adapter collects equalities from the case conjunction. The polynomial
library proposes a Gröbner basis with cofactors, reduces the residual and
composes the quotients back to the **original** generators. `residual_sound`
uses `expand_sound` to compare the substituted expression to that sum of
products. A checked zero with total symbol padding handles direct identities
and preserves strict atom coverage. `combination_zero` proves vanishing on
the case variety, assuming defined zero generators and defined cofactors.
The adapter uses total polynomial trees for these and for replacements on
this path. A zero numerator over a vanishing denominator cannot match a
defined sum. A guard the reader cannot justify is not stripped.

A successful member-only check is capped at `numerically_checked`, even if
all the residuals passed exactly. Remaining cases use the sampler with a
fresh evaluation cache seeded by simultaneous values (possibly enclosures),
checking both sides under the condition. Domain membership must also pass.
A witnessed wrong or undefined solution refutes; no usable checks, empty
answers without a count, unreadable set parts (including an unevaluated
remainder), or unhandled top-level guards give no positive evidence. The
checker does not infer exhaustive cases or completeness for systems,
restricted domains, symbolic parameters or families.

**Adapter boundary.** Rust binds the solution head, input equation and
unknown tuple, decodes equality as left minus right, interns distinct
unknown symbols first, maps literals and guard syntax as in Stage 2b, and
reads every member. Only finite scalar symbols may occupy atom slots, not
opaque calls hiding an unknown. The proof path requires one explicit
complex unknown (default or `Complexes`), one equation, one unconditional
`FiniteSet`, no other symbols, and a matching answer header. It accepts
exactly evaluable Gaussian rational members; irrational radicals and
algebraic root objects generally require boxes. Current search limits include
48 degrees, 64 listed values, 1,024 tree visits and depth 64 per lowering.
Case search is limited to 16 slots, 12 generators and 32 terms per proposed
cofactor. Budget refusal is not a disproof. No dispatched engine operation
is used for these decisions. The separate per-claim Lean replay described
in [certification](certification.md) can still give `lean_certified` when
it establishes its own completeness theorem.

### Other checkers

| Checker | Decides | Entry | Builds on | Notes |
|---|---|---|---|---|
| `lift_repeated` (`substitute_back`) | rebuilding `reduced` with the definitions gives the input node | `lifted.rs:44`, verdict `:67` | `ctx.construct` (trusts construction), `IdMap` memo | Restructure to compare trees modulo canonical argument order without constructing; claim not bound (B9) |
| `convert_units` (`unit_conversion`) | both sides are the same monomial in SI base keys with exact rational scales | `crates/units/src/certify.rs:44`, verdict `:51` | `Rational`, unit catalogue, `content_hash` as an atom key, `BTreeMap` | Unsound powers (B4); hash keys must become atom IDs; catalogue scales are hypotheses |

### Algebra (`checkers/polynomial/`)

All paths read expressions through `Atoms` and `Reading` (`reading.rs`) into
the reference `Polynomial` over ℚ(i) (`arithmetic.rs`). Atoms are independent
variables. None of `checkers/` is extracted today.

| # | Path | Decides | Entry | Builds on |
|---|---|---|---|---|
| 1 | rational identity | `input = result` as rational functions in independent atoms, *with equal domains*: same value atoms, cross products equal, and each side's obstructions (denominators, inverted bases, unshared `a ≠ b` guards) vanish only where the other side's do (`p ∣ (∏ q)^deg p`) | `identity` `mod.rs:198` → `exact_identity` `:331`, `vanish_together` `:434`; operations `expand`, `factor`, `cancel`, `together`; certificates `expansion`, `factorization` (`:105`) | Gaussian, Polynomial, Reading (B1, B2) |
| 2 | Euler coordinates | identity and equal domains, for all complex values of the symbols, of rational expressions in `exp`/`sin`/`cos`/`tan`/`sinh`/`cosh`/`tanh` of affine forms with ℚ(i) coefficients. These are read as Laurent monomials in `exp(x/d)`, `exp(ix/d)`, `exp(1/d)`, and `exp(i/d)`, with `d = lcm ≤ 4096`; tan and tanh add `P² + Q²` obstructions; exp coordinates are units | `euler::identity` `euler.rs:543`, `euler::step` `:549` (from `mod.rs:163`, `:329`, `:405`, `:423`) | #1 plus `stored_facts` and registry lookups. Traced sound |
| 3 | `same_rational_function` | cross products equal after reducing `a^(1/d)` by `r^d = a` and `cos²`/`cosh²` by `1 ∓ sin²`/`sinh²`; domains *not* compared | `mod.rs:226` (used by `derivatives/antiderivative.rs:143,150`, `obstruction.rs:129`) | #1; a `0/0` side matches anything (B1) |
| 4 | `degree` | total degree in the listed atoms | `degree.rs:65`, verdict `:89` | Atoms (B8) |
| 5 | `gcd` | `g ∣ a`, `g ∣ b`, and coprime cofactors by Bézout, by Euclid in one atom, or because one cofactor is constant | `gcd.rs:17`, `:38`, `:62`, `:96`, `:102` | Polynomial division |
| 6 | `pseudo_remainder`, `resultant`, `discriminant`, `subresultants` | `lc(b)^(m−n+1)·a = q·b + r` with `deg r < n`; the Sylvester determinant by Bareiss; `lc·disc = ±res(f, f′)`; the `S_j` determinants; results keep exactly the input guards | `remainder.rs:77`, `variable.rs:134` (`decide`), `resultant.rs:22-128`, `subresultants.rs:92`, `:147`, `sylvester.rs` | `InVariable` (`RefCell<IdMap>` memo), Bareiss (B8; atoms of the result are not domain-checked, B11) |
| 7 | Gröbner | `G` is the reduced Gröbner basis of `⟨F⟩` (Buchberger's criterion plus both inclusions); reduction `f = Σ qᵢdᵢ + r` with `r` reduced; deterministic remainder | `groebner/mod.rs:284`, `:494`, `:644` | `groebner/terms.rs` (own term lists, `IdMap`, `&dyn Fn` at `:182`, `:339`, `expect` at `:190-201`, unchecked `u32` exponent sums at `terms.rs:108,125`) |

Aeneas obstacles shared by all of them:

- `BTreeMap<Vec<u32>, Gaussian>`;
- `Atoms::of` worklist with `IdMap`/`IdSet`;
- recursive `read` through `ctx.view`;
- closures (`reading.rs:76-81`, `euler.rs:497-515`);
- `Input<'a>` borrowing slices;
- `RefCell` memo (`variable.rs:24`);
- trait `Coefficient` with `&dyn Fn` (`remainder.rs:160-192`);
- `ctx.check()` in every loop.

Restructuring follows the shared roots:

- The adapter emits the tree and the atom list. Per atom, it also reports
  whether the atom contains a listed variable, which closes B8.
- The core implements `read`, `exact_identity`, `vanish_together`, the Euler
  reading, `degree`, `gcd`, `prem`, Bareiss, the subresultants, and the
  Gröbner check over the pair-of-rational-polynomials form.
- `Coefficient` is specialized to its two concrete types, and the `dyn Fn`
  parameters become enums.

### Roots and algebraic numbers (`checkers/roots/`)

| # | Path | Proof-level verdict | Lower levels |
|---|---|---|---|
| 8 | `root_isolation` | Extracted Sturm intervals and `core/isolation/complex.rs::isolate` (Gaussian-rational Newton contraction), composed with degree, order, and multiplicities | A declined certificate can still use independent per-claim Lean replay. Without a certificate `root_counts` checks enclosures, not equality. |
| 9 | `minimal_polynomial`, `to_root` | `annuls`, `minimal_sound`, and singleton identification in real or complex boxes, for supported quotient towers and irreducibility witnesses | Result enclosures and a winding count alone give no proof of equality. |

#### Stage 6 as built: root isolation and algebraic values

The extracted Rust is in `crates/checking/src/core/isolation.rs`, linked
in `Verin.Extracted.Checking.Gaussian`. Proofs below are in
`lean/Verin/Verified/Checking/Isolation/`. Search, including the elimination
in `roots/quotient.rs`, is untrusted. Neither the engine's `expand` nor a
factorization returned by the engine decides these claims.

**Signed remainders.** Search in `roots/real.rs` sends rational coefficients
in literal slots. `sequence_sound` checks `p + r = k·q` in the Gaussian
polynomial ring for every adjacent pair, strict degree decrease and an
actual zero last remainder. `starts` identifies the second entry with the
formal derivative computed by the extracted dual Horner fold. These facts
instantiate `Verin.Theory.Sturm.Chain` with positive multiplier one.
`variations_sound` evaluates by rational Horner and skips zero entries,
retaining the last nonzero sign. `isolate_sound` uses
`Verin.Rules.realRootIsolationCertificate`: a point must itself be a zero;
a nondegenerate interval has ordered, root-free ends and a variation drop
of exactly one. This also proves strict interior membership. Two adjacent
boxes may touch, but two identical points cannot pass `separated_sound`.

**Product and completeness.** The adapter serializes the claimed polynomial
as `w.p` and constructs the literal product of factor trees repeated by
multiplicity (`ProductTree`). `Solutions.count_sound` uses `expand_sound`
on that product, and Stage 4b `gcd_cofactors_spec` on the polynomial and
its derivative, including the Bézout identity. The number of distinct
complex roots must equal the number of rows, the sum of the degrees **before**
repetition. This single maximal-count test rules out both a repeated root
within a factor and a shared root between factors. No decisions from a
library gcd or square-free decomposition are needed. `block_sound` proves
that each ordered factor subsequence gives its exact root multiset;
`verify_sound` multiplies back. `root_isolation_sound` gives a nondecreasing
list with exactly the input polynomial's complex root multiset and the
actual result as the requested selection (whole list, real-only, or one
index after multiplicity expansion). This proof covers `real_roots` only
when **all** boxes are real. The separate operation sampler rereads the
original expression by the Stage 3 identity core, without engine expansion.

**Complex rectangles.** The extracted check in `core/isolation/complex.rs`
uses a Newton contraction, rather than formalizing the winding algorithm.
Mathlib's contraction-mapping theorem supplies a fixed point on a closed
ball, and the same strict Lipschitz bound excludes another fixed point in
the checked closed rectangle. This needs only rational arithmetic and a
Horner recurrence, not a proof of the search, boundary crossings or the
argument principle.

For the proposed Gaussian-rational center `c`, radius `r`, and multiplier
`s`, the extracted Horner fold computes `p(c)`, a slope `d`, and an upper
bound `E` on the two-point linearization defect divided by `|x−y|` in
the rectangle. The taxicab norm bounds the complex norm from above. The
check requires `2·(||1−s·d||₁ + ||s||₁·E) < 1`,
`2·||s·p(c)||₁ < r`, and strict margins for the ball in both coordinates.
`ComplexIsolation.isolate_sound` interprets those exact operations and
proves one interior root, with none on the checked boundary. A proposed
subrectangle is allowed only if both inclusions pass the extracted interval
checker (`refined_root`). Rational Newton iterates and the ordinary isolator
may propose subrectangles; a winding count, successful or not, is not a
premise of this theorem. Conjugation can supply the mirrored cell.

`cover_sound` accounts for all roots of a factor: every cell supplies a
root in its inner region, the regions separate those roots, and the
number of cells equals the degree. In particular, the original closed
complex rectangles each contain one root of multiplicity one and no
boundary root, even if existence used a smaller rectangle. Mixed layouts
use the same checked Sturm intervals for real cells. The extracted product
and distinct count bind the factors to the input, and
`ComplexIsolation.root_isolation_sound` combines their root multisets with
order, multiplicity expansion and the all/real/indexed selection.
`indexed_solution_sound` combines an exhaustive factor layout with the
extracted residual identity for finite `solve` answers of indexed nodes
from a common square-free polynomial.

**Projection ties.** An overlapping real projection is not evidence of an
equal real part. `ties::transition` checks a proposed pair-sum polynomial
`s` by the identity `(X−Y)·s(X+Y) ∈ (p(X),p(Y))` for each factor.
`projection_sound` applies that check at a nonreal root and its conjugate;
`transition_sound` uses the extracted Sturm test in the doubled hull and
strict imaginary-magnitude order. A mirror pair is negative first. The
independent per-claim Lean replay still checks its own winding-based
witness; it neither supplies premises to, nor is required by, the extracted
contraction path. If the exact path declines, legacy diagnostics may
refute a payload or validate it for that independent replay, but cannot
promote it to `verin_proved`.

**Quotient tower.** `roots/tower.rs` presents each extension by a new
slot and its defining equation. Repeated occurrences share slots. For a
principal rational power `y=x^(n/d)`, the relation is `y^d−x^n`; it does
not select a branch by itself. An inverse requires a certified nonzero
base and `xy−1`; an indexed root requires the ordered list proof
above. Instead of trusting dense basis arithmetic, the polynomial library
proposes cofactors for `q(e)` in the triangular ideal. `annuls_sound`
checks the actual Horner tree after simultaneous substitution and the
sum of multiples of the defining equations through `residual_sound`.
`Triangular.onCase` justifies those equations. No independence, reduced
quotient or choice of conjugates is assumed. Failure to reduce the proposed
factor directly (e.g. some dependent radicals) is not a proof of inequality.

`minimal_sound` consumes exactly this zero and irreducibility over ℚ to
identify the monic normalization with `minpoly`. The shared interface to
the factor-structure work is the **same** constant-first primitive positive
integer vector and its irreducibility verdict, not the modular search or
`IntegerPolynomial::factor`. `minimal_tower_replay_sound` now composes the
shared bounded irreducibility replay with the annihilation proof. Direct
`to_root` equality needs no irreducibility, though the `algebraic_value`
payload must also validate its irreducibility witness. `Bounds.lean` checks
rational endpoint sums, all four product corners, reciprocal endpoint
products away from zero, and nonnegative square-root bounds by squaring.
`Enclosed.sound` composes them. `to_root_sound` proves equality by two
zeros in one certified interval, or `identifies` matches a zero to a
certified indexed root. `ComplexIsolation.Value` uses the same extracted
real bounds on each coordinate, with exact principal-branch lemmas for
supported radicals. A complex indexed generator comes from the same
exhaustive layout as the root-list checker. Proximity alone never suffices.

**Boundary.** Rust binds the claim, decodes the kernel syntax and literal
slots, normalizes integer content/sign, checks the local indices, block
layout, multiplicity permutation and selection, and associates generator
slots and enclosure traces with that syntax. Witness generation, including
ball proposals, cannot authorize a proof. The old annihilator, modular,
box and winding checks may still reject invalid payloads. Search limits
include degree 48 on the proved isolation paths, 12 tower generators,
128 visits and depth 32, and degree 5 per factor for the projection
identity. Unsuccessful contraction proposals and unsupported order or
identification witnesses decline rather than assuming a root.
These checks do not replace or require the [per-claim Lean replay](certification.md).

### Calculus (`checkers/derivatives/`, `checkers/limits/`)

| # | Path | Decides | Entry | Builds on |
|---|---|---|---|---|
| 10 | `derivative`, `jacobian` (`taylor_at_points`) | **not exact for a symbol variable**: jets of the input are compared with the result at sample points (`numerically_checked`). `verin_proved` only through the closed-claim rule, when the variable is an application such as `g(0)` and no symbol is free (which hits B3) | `derivatives/mod.rs:66`, `:93`, `:139`, `:160` → `check_claims` `:259` → `sampling.rs:104`; jets in `taylor.rs` | jets over Gaussian and boxes, `IdMap` memo, constant shortcut (B13) |
| 11a | antiderivative, closed | no free symbols: jets of `F` at one exact point | `antiderivative.rs:86` → `sampling.rs:104` | jets, closed-claim rule |
| 11 | antiderivative, exact | `F′` (from the **engine** `derivative`, `antiderivative.rs:121`) and `f`, with guards dropped and `log|u|` read as `log u` for real `u`, are the same rational function (`same_rational_function`), optionally after the Euler normalization `normalize` (`:257`) | `antiderivative.rs:64`, verdict `:83`; `exactly` `:112` | engine `derivative` and construction, #3 (B14) |
| 12 | non-elementarity (obstruction) | an integral has no elementary antiderivative, by Liouville-type obstructions for `t = exp(U/V)` or `log(U/V)`: an exponential preimage witness, log limited integration, or a normal simple pole (a Wronskian nonvanishing test, square-freeness, and degree conditions on the certificate's `A`, `D`, `p`, `q`); see the three-case soundness trace below | `obstruction.rs:92`, verdict `:180` | `verin_polynomials::RationalPolynomial` (derivative, multiply, `divide_with_remainder`), #3 |
| 13 | series, exact | the claimed expansion's sparse jets, with valuations, log weights, and symbolic coefficients (parameters as formal indeterminates), equal the exactly computed ones along the path `a ± t` or `±1/t` | `series.rs:169-174` → `series/exact.rs:333` `verify` | Gaussian, `BTreeMap<Key, Gaussian>` jets with `split_off` (`jet.rs:48,98`), `Expr::to_bits` keys (`exact.rs:226,407`), fuel-bounded reader (`exact.rs:197`, good for Aeneas) |
| 14 | series, closed | Taylor coefficients at a numeric centre by forward-mode jets, with a closed exact evaluation | `series.rs:227` → `sampling.rs:104` | jets, closed-claim rule (B3, B13) |
| 15 | limits of rational functions at `±∞` | from the leading coefficients and degrees of numerator and denominator in the one atom | `limits/rational.rs:21`, verdicts `:57`, `:64` | Reading, Gaussian, Evaluator |
| 16 | limits by leading jets | leading terms of numerator and denominator jets at a finite point decide a value, an infinity, or one-sided infinities | `limits/jets.rs:133`, verdicts `:202`, `:242` | jets, Evaluator; zero-radius boxes count as exact (`jets.rs:66-76`) (B3, B13) |
| 17 | unevaluated limit | any `limit(...)` result | `limits/mod.rs:146` | B7 |

Aeneas obstacles:

- `IdMap` jet memo (`taylor.rs`);
- recursion through `Ctx`;
- registry lookups of named functions (`taylor/named.rs`);
- engine calls (`ctx.call_named("derivative")`);
- the `HashSet` worklist in `has_guards` (`limits/mod.rs:207`);
- closures in sampling.

Restructuring:

- Jets become a core over the adapter's tree with a fixed order, and
  `Vec<Gaussian>` coefficients.
- The antiderivative path uses the core derivative from stage 5 instead of
  the engine's.
- Limits at `±∞` reuse the reading core directly. This is the smallest
  calculus win.

## Soundness statements

All statements use `Verin.Verified.Translation.Semantics`, extended with
partial atoms. `⟦e⟧ρ : Option ℂ` is `sourceDenotation`, and `ρ ⊨ wf` says that
`ρ` respects declared sorts and the adapter's attested facts. `OnOk` makes
every statement partial. Below, `Γ` is a guard list and `e ≐ f` abbreviates
`∀ ρ ⊨ wf, ⟦e⟧ρ = ⟦f⟧ρ` (equal partial values).

```lean
-- Root: Gaussian rationals (extracted `gaussian::Gaussian`).
def G.val (z : Gaussian) : ℂ := ⟨ratValue z.real, ratValue z.imaginary⟩
theorem multiply_spec : OnOk (multiply a b) fun c => c.val = a.val * b.val
theorem power_spec :
  OnOk (power x e) fun
    | .Value v     => PowerDefined x.val e.val ∧ v.val = x.val ^ e.val   -- principal cpow
    | .Undefined   => ¬ PowerDefined x.val e.val
    | .NotExact    => True

-- Root: exact evaluator (no boxes used).
theorem eval_sound (ρ : Point) (e : Expr) :
  OnOk (evalExact ρ e) fun
    | .Value v   => ⟦e⟧ (env ρ) = some v.val
    | .Undefined => ⟦e⟧ (env ρ) = none
    | _          => True
theorem truth_sound : OnOk (truthExact ρ c) fun
    | .True => (sourceProp (env ρ) c) = some True | .False => … | _ => True

-- Closed claims (sampling.rs:104 after the fix): no free symbols, no
-- declared-function applications, no box-decided step.
theorem closed_claim_sound :
  closed l r Γ → OnOk (checkClosed l r Γ) fun ok => ok = true →
    ∀ v, (⟦l⟧ ∅ = some v ∧ guardsHold Γ) → ⟦r⟧ ∅ = some v

-- Rational-function identity with equal domains (exact_identity).
theorem identity_sound (atoms : Atoms) :
  OnOk (exactIdentity l Γl r Γr) fun ok => ok = true →
    ∀ ρ ⊨ wf, ⟦guarded l Γl⟧ρ = ⟦guarded r Γr⟧ρ
-- Proof shape: (1) reading_spec: read e = (n, d, Z) →
--   (⟦e⟧ρ ≠ none ↔ atomsDefined e ρ ∧ ∀ z ∈ d :: Z, eval z ρ ≠ 0) ∧ (… → ⟦e⟧ρ = n/d);
--   with every z ∈ d :: Z a nonzero polynomial (the B1 fix);
-- (2) cross products equal in MvPolynomial ⇒ n₁/d₁ = n₂/d₂ where both d ≠ 0;
-- (3) p ∣ (∏ q)^k in MvPolynomial ⇒ V(p) ⊆ ⋃ V(q) (vanish_together);
-- (4) atoms of both sides, values *and guards*, coincide, or each extra
--     atom's definedness is an obligation (the B2 fix).

-- Euler coordinates (euler::identity, euler::step).
-- coord ρ : Fin (3n+2) → ℂ sends symbol i to ρ xᵢ, the pair (2i, 2i+1) to
-- exp(xᵢ/D), exp(I·xᵢ/D), the constant pair to exp(1/D), exp(I/D).
theorem euler_read_spec : read e = some (n, d, Z) →
  ∀ ρ, ⟦e⟧ρ = if (∀ z ∈ d :: Z, eval (coord ρ) z ≠ 0) then some (eval (coord ρ) n / eval (coord ρ) d) else none
theorem euler_identity_sound :
  OnOk (eulerIdentity l r) fun ok => ok = true → ∀ ρ ⊨ wf, ⟦l⟧ρ = ⟦r⟧ρ
-- Needs: exp(q·x) = exp(x/D)^(qD) for qD ∈ ℤ (Complex.exp_int_mul),
-- sin z = (exp(iz) − exp(−iz))/(2i), cos, tan, sinh, cosh, tanh likewise;
-- units: exp never vanishes (Complex.exp_ne_zero).
-- check_step's shortcut additionally needs: unconditional equality of partial
-- values implies the step under any conditions (trivial).

-- Derivative (new exact path; today derivative is sample-only).
theorem derivative_sound :
  OnOk (checkDerivative F x f) fun ok => ok = true →
    ∀ ρ ⊨ wf, ⟦F⟧ρ ≠ none → (∀ᶠ t in 𝓝 (ρ x), ⟦F⟧(ρ[x↦t]) ≠ none) →
      HasDerivAt (fun t => (⟦F⟧(ρ[x↦t])).get!) ((⟦f⟧ρ).get!) (ρ x)
-- Real variables: HasDerivAt over ℝ along the real line; complex: complex derivative.

-- Antiderivative (antiderivative::exactly).
theorem antiderivative_sound :
  OnOk (checkAntiderivative f x F) fun ok => ok = true →
    ∀ ρ ⊨ wf, ⟦F⟧ρ ≠ none → ⟦f⟧ρ ≠ none → (F differentiable near ρ x) →
      HasDerivAt (F along x) (⟦f⟧ρ).get! (ρ x)

-- Matrices, numbers only.
theorem inverse_sound   : checkInverse A R = true → A.dims square → toMatrix A * toMatrix R = 1
theorem solve_lin_sound : checkLinearSolve A X B = true → toMatrix A * toMatrix X = toMatrix B
theorem rowReduce_spec  : OnOk (rowReduce M) fun r => r.reduced = rref (toMatrix M) ∧ r.det = (toMatrix M).det
theorem det_sound       : checkDeterminant A v = true → A.square ∧ (toMatrix A).det = v.val   -- B10 fix
theorem nullSpace_sound : checkNullSpace A V = true →
    Submodule.span ℚ(i) (set V) = LinearMap.ker (toLin A) ∧ LinearIndependent ℚ(i) V

-- Algebra certificates (gcd, pseudo-division, resultant, degree): stated over
-- MvPolynomial (Fin n) ℚ(i) after reading, e.g.
theorem gcd_sound : checkGcd a b g ca cb s? t? = true →
    a = g * ca ∧ b = g * cb ∧ (∃ s t, s * a + t * b = g ∨ coprimality witness)
theorem pseudo_sound : checkPseudo a b r q = true →
    C (lc b)^(deg a − deg b + 1) * a = q * b + r ∧ deg r < deg b
theorem resultant_sound : checkResultant a b x r = true → Polynomial.resultant a b = r

-- Solutions (after B6 fixes): only the claim it checks.
theorem solutions_members_sound : checkSolutions eqs xs S = .proved →
    ∀ case ∈ S, ∀ s ∈ listed case, ∀ ρ ⊨ case.condition, ⟦eqs⟧(ρ[xs↦s]) = some 0
theorem solutions_count_sound  : countRoots p S = .proved → listed S = p.rootSet ℂ  -- with pairwise distinctness

-- Units.
theorem units_sound : checkUnits v r = true → ∀ ρ ⊨ wf, ⟦v⟧ρ = ⟦r⟧ρ   -- with catalogue scales as hypotheses

-- Limits at ±∞ of rational functions (limits/rational.rs); Mathlib has
-- Polynomial.div_tendsto_leadingCoeff_div_of_degree_eq, div_tendsto_zero_of_degree_lt,
-- div_tendsto_atTop_of_degree_gt.
theorem limit_rational_sound : checkLimitRational p q dir r = true →
    Tendsto (fun t : ℝ => eval t p / eval t q) (if dir = 1 then atTop else atBot) (target r)
-- target r = 𝓝 v, atTop/atBot for ±∞, cocompact ℂ for complex_infinity.

-- Jets (taylor.rs, limits/jets.rs, series closed path). Needs analyticity:
-- B13 shows the code currently assumes it for sign.
theorem jet_sound : jet e a n = some c → (AnalyticAt ℂ ⟦e⟧ a) →
    ∀ k ≤ n, iteratedDeriv k (fun t => ⟦e⟧ (a + t)) 0 / k! = (c k).val
theorem limit_jets_sound : checkLimitJets e a side r = .proved →
    Tendsto ⟦e⟧ (𝓝[side] a) (target r)

-- Series, exact sparse jets (series/exact.rs). The path is x(t) = a ± t or ±1/t.
theorem series_sound : verify e S = true →
    (fun t => ⟦e⟧ (x t) - Σ k, cₖ (log t) * t ^ pₖ) =O[𝓝[Ω] 0] (fun t => t ^ order * |log t| ^ logs)
```

## Staged order

Each stage lands with its extraction (`just extract-checking --check` in the
gate), its Lean proof, a property test of the native fast path against the
verified core where one exists, and a must-fail test per bug it closes. Independent stages can proceed in parallel.

**Stage 0: fix and fence. No extraction; blocks nothing else.**

- Fix B1 to B14, each with a must-fail test in `crates/checking/tests/checking/`.
- Bind every certificate's claim to its payload. `check_certificate` recomputes
  the claim from the payload and requires handle equality with
  `certificate.claim`, or returns `Failed`. This is one helper beside
  `claims::claim`, called from each kind's checker.
- Add `verified` to `Checks`. Make `verin_proved` unreachable from any path
  that calls `ctx.call_named` (solve, antiderivative, and others; see the
  inventory), so those paths become `numerically_checked` or keep a recorded
  exception pending open question 1.

**Stage 1: Gaussian rationals. The smallest trust-root win.**

- Move `gaussian.rs` to `core/gaussian.rs`, then create `just extract-checking`
  and `Verin.Verified.Checking.Gaussian`.
- Prove `add`, `multiply`, `reciprocal`, `divide`, `integer_power`, and the
  branch rule of `power`, with root search as a native proposal.
- This is about 230 lines on top of an already-proved `Rational`, and every
  exact checker uses it.
  The Gaussian model links to the extracted `Rational` definitions. Its
  theorems state complex denotation and normalized rational coordinates under
  the existing arithmetic workspace bounds. Root discovery is not in the
  proof: the core checks the candidate's positivity and exact magnitude,
  and negative real bases use the principal imaginary square root. This
  verifies a component, not a whole checker; `Checks::verified` stays false
  for checkers that use this component.

**Stage 2: closed exact checks. Depends on 1; the two parts are independent.**

- **2a, numbers-only matrices.** Move `PointMatrix` and `row_reduce` into the
  core. Prove multiplication first, which covers `inverse`, `linear_solve`,
  and `matrix_power` (multiply-back only), then Gauss-Jordan, which covers
  `determinant`, `rank`, `row_reduce`, `pivot_columns`, `null_space`, the
  cofactors, and the spaces. These are the first whole operations whose
  `verin_proved` is fully proved.
- **2b, the exact evaluator for closed claims.** Build the tree adapter, with
  `Kind::Atom` and the literal table. Then the structural exact evaluator over
  it, `truth` for exact comparisons, and the defunctionalized `Property`.
  Together these cover the no-symbol rule for `simplify`, `assume`, claims,
  steps, the numbers-only matrices, and the closed value comparisons in
  `limits/rational` and `limits/jets`. Boxes stay outside.

**Stage 3: the identity core. Depends on 1 and on the tree adapter from 2b.**

- **3a.** Represent Gaussian polynomials as pairs of extracted
  `MultivariateRationalPolynomial`s. Prove `vanish_together` and the cross
  products, which needs the open `add` and single-term contracts of
  `Verin.Verified.Poly.Multivariate`.
- **3b.** The reading core over the tree, with `reading_spec`.
- Once both land, `expand`, `factor`, `cancel`, `together`, exact `simplify`,
  the `expansion`/`factorization` certificates, and the exact ending of
  `rewrite_chain` are proved. This is the biggest single win by call volume.
- 3a and 3b can proceed independently.

**Stage 4: three independent components, after 3.**

- **4a, Euler coordinates (`euler.rs`).** Linear forms, the coordinate
  lattice, the wave readings, and the obstruction list. The proof is
  `euler_read_spec` plus `identity_sound` from stage 3. This turns exact
  trig/exp identities into proved checks.
- **4b, algebra certificates.** `gcd_cofactors` (multiply-back and Bézout),
  `pseudo_division`, `degree`, `resultant`/`discriminant`/`subresultants`
  (Sylvester determinants by the Gauss-Jordan core from 2a), and
  `lifted_definitions`. The last one is restructured to compare trees modulo
  argument order instead of rebuilding through `ctx.construct`, which trusts
  construction.
- **4c, units.** The monomial reader after the B4 fix, with catalogue scales
  as stated hypotheses.

**Stage 5: derivatives and antiderivatives. Depends on 3 and 4a.**

- Add a *new* exact derivative checker. It differentiates the reading in the
  core: a quotient rule on numerator and denominator, and a derivative table
  for Euler coordinates and atoms whose derivative is again in the field
  (`exp`, `sin`/`cos` pairs, `log` as `u'/u`, and integer powers). Then it
  compares with stage 3.
- Today `derivative` is sample-only (`numerically_checked`), so this *raises*
  its evidence. It also replaces the engine `derivative` call inside
  `antiderivative::exactly`, which today trusts the engine.
- The proof uses Mathlib's `HasDerivAt` rules for `+`, `·`, `/`, `exp`, `sin`,
  `cos`, and `log` off the cut. The domain hypotheses come from the reading's
  nonzero list. `log` needs "off the slit" as an extra obligation, which the
  reading must emit.

**Stage 6: the rest, in order of payoff.**

- **Series** (`derivatives/series.rs`) and **limit jets** (`limits/jets.rs`)
  reuse stages 2b and 5.
- **Roots, minimal polynomials, and Gröbner bases** already reach
  `lean_certified` through replay for most shapes (root isolation, algebraic
  values, Gröbner certificates). Extracting their exact checkers buys little
  where Lean is installed, so do it last, or make their `verin_proved` require
  the replay to succeed.
- **Obstruction** is not scheduled (open question 4).

Parallelism summary: stage 0 runs alone. Stage 1 runs alone. Then 2a ∥ 2b, then
3a ∥ 3b, then 4a ∥ 4b ∥ 4c, then 5, and 6. The open polynomial contracts (multivariate `add`, single-term
multiplication, and the division loop trace) are on the critical path for 3a.

### Stage 3a as built: Gaussian polynomial identities

`crates/checking/src/core/identity.rs` accepts `GaussianPolynomial { real,
imaginary }`. Both fields are canonical `MultivariateRationalPolynomial`s
in the **same** ring: width `n`, one monomial order (the adapter uses
`Lexicographic`), and atom index `i` denoting variable `i` in every value
and guard on both sides. Each field has its own sparse support. The
meaning is `map(real) + C(I) * map(imaginary)`; `I` is a coefficient, not
an extra variable. The order is an implementation choice, not a premise
about variable values. The pair operations return `PolynomialError` on
failure. A size refusal is `Undecided`, not an assertion of inequality.

The reader provides numerator and denominator pairs and **all** nonzero
obligations, not just poles still visible after cancellation. Compare
`a/b` and `c/d` with `cross_products(a,b,c,d,run)`. For an unshared
`a/b ≠ c/d` guard, append `cross_difference(a,b,c,d,run)` and keep both
fractions' denominator and inherited restrictions. A zero obligation
must decline the proof **before** discarding nonzero constants. Supply
`Obstruction { polynomial, exponent }` for each remaining restriction;
`exponent` is a positive witness hint, usually total degree. Check
`vanish_together(left,right,run)` and the reverse. None of this compares
atom definedness: the reader must separately account for partial atoms
that disappeared from the polynomial. Shared guards can be left on both
sides. Stage 3b owns tree traversal, not the coefficient representation.

The theorems in `Verin.Verified.Checking.Identity` apply to returning
calls of the extracted Rust, not to an idealized test. `Valid` requires
both canonical rational coordinates at one arity and order. `poly` embeds
them in Mathlib's `MvPolynomial (Fin n) ℚ(i)` (`Dense.QI`). `divideExact`
proves multiply-back and a nonzero divisor, using coefficient conjugation
without conjugating the variables. `crossProducts` proves both denominators
are nonzero polynomials and the cross products equal. `differenceNonzero`
justifies the guard test where both denominators evaluate nonzero.
`vanishTogether` proves one inclusion for every ring homomorphism into ℂ:
if all factors on the right evaluate nonzero, the product is nonzero,
so a divisor of its power cannot vanish. `identity_sound` combines the
three successful checks. It makes no claim about a refused witness.

### Stages 3a and 3b together: the exact identity verdict

`Verin.Verified.Checking.Claim.expand_sound` starts with **one successful
Rust call**, `core::claim::proves(width, left, right, literals, run)`.
For every complex value `z`, the left guarded subject denotes `z` iff the
right one does, in every partial environment consistent with the literal
table. In particular, if either side is undefined so is the other. The
only input premises are `Table` (canonical rational literals and their
values) and `ValidSubject` (canonical rational power proposals). Neither
requires a successful read, a nonzero denominator or a guard to hold.

The concrete `Ring` dictionary reads directly into Gaussian pairs.
`Seeds` verifies constant and variable injection including both exponent
layouts; `Algebra` proves `Reading.AlgebraSpec` using the extracted pair
operations. No reference-map conversion or packing premise remains.
`covered` checks partial atom coverage in the other value for every
value and unshared guard argument. `collect` multiplies all inverted
factors into the denominator obstruction. `inspect` adds both argument
domains and the cross difference for each `UnlessEqual`. The singleton
products are tested in both directions. A positive exponent hint cannot
bypass actual division. `readerIdentity` remains a generic interface for
other readers; `expand_sound` needs no caller-supplied algebra laws.

`expand`, `together` and a bound `expansion` certificate grant
`VerinProved` only on this verdict, even for identical handles. Closed
sample agreement in their fallback gives numerical evidence, not this
proof. The theorem also covers the rational identity branch of `simplify`
and the exact rational ending of `rewrite_chain`. It proves the identity
part of `factor`, `factorization` and `cancel`, not irreducibility,
square-freeness or lowest terms. Independent rewrite steps, radical
reductions and Euler identities are not inputs to this theorem. This is
not a change to `lean_certified` or to the separate proof exporter.

The R3 structure replay is separate. `bezout_sound` verifies a unit
Bézout identity; `local_bezout_sound` verifies a nonzero linear combination
independent of the selected variable. A local identity in every variable is
enough for coprimality (for example `x` and `y`), without requiring the
polynomials to generate the unit ideal. Fraction-free search proposes the
multipliers but is not part of the proof. `partial_sound` checks formal
partial derivatives term by term, including missing/extra terms and the
Gaussian coefficient. Local Bézout replay against the derivatives rules
out any repeated nonconstant divisor. Positive exponents come from the
presented product, not from recomputing a factorization. The distinct
presented bases must also be pairwise coprime, so a repeated factor
cannot be hidden across two square-free bases.

`factor_sound`, `factorization_sound`, and `cancel_sound` compose these
verdicts with `expand_sound`. Their trusted inputs include the expression
reader's atom/coordinate correspondence and the product decomposition
from the presented syntax. Integer content normalization is still an
adapter check. The univariate branch proves linear irreducibility and
bounded quadratic irreducibility by checking a negative discriminant or
a discriminant strictly between consecutive integer squares. For a monic
quartic the extracted shift checker can verify a bounded integer translation
to `x^4 + b*x^2 + c`. One quadratic check rules out linear factors and a
product of even quadratics. Another rules out a common constant term if
`c` is nonsquare; when `c` is a square, two checks handle the two possible
signs of that term. Neither shift search nor square-root search is trusted.
For other univariate cases, the checker can replay a Zassenhaus witness.
`ZassenhausReplay.sound` proves irreducibility over ℚ and feeds the same
`RationalReplay` used by `factor_sound`, `factorization_sound` and
`minimal_replay_sound`. The extracted code checks a prime by bounded trial
division, matches the coefficient images (including implicit zeros), and
checks that the degree is preserved and the reduction is separable. It
checks irreducibility of each monic lifted factor's residue by running all
Frobenius tests through half its degree. The hint producer's division and
extended GCD outputs are checked for canonical representation and size,
then used only if their modular product and Bézout identities replay.

The modulus replay computes an exact prime power strictly above twice
the scaled Mignotte bound. `lifted_accepts_sound` checks the scaled product
congruence and replays the centered products of every nonempty ordered
subset through half the input degree. A nonzero pseudo-remainder excludes
rational divisibility. The Mignotte bound, uniqueness of the centered
representative and of the Hensel lift, and ordered-subset coverage show
that this cannot miss a proper rational factor. Recombination uses the
checked prime and prime power; the Hensel iterations that produce a hint
do not have to be trusted.

The bounded general path currently admits primes at most 1,000,000,
input degree at most 32 on 64-bit indices (20 on 32-bit indices), and
input coefficients at most 2,048 bits. Per-call storage checks cover
intermediate products and pseudo-division. The expression adapter still
reads dense polynomials, connects the degree and monicity checks to those
readings, and supplies the field constants and the run context. For an
operation without lifts, the checker searches primes through 251 for
hints; it returns `Inconclusive` if it cannot prove the answer. A minimal
polynomial can still be *proposed* by the engine's factorization, but only
replay can establish its irreducibility. Minimality also needs checked
quotient annihilation (`minimal_tower_replay_sound`); proving the proposed
polynomial irreducible is not enough to identify an unsupported root.
The existing separately proved
linear, quadratic and shifted-even quartic paths do not require a lift.

The trusted boundary is decoding kernel objects, which the extracted
code cannot inspect. The registry binds an operation's arguments or
checks a certificate's tuple/equality against its two payload handles.
`checkers/polynomial/reading.rs` copies canonical rational values to one
table, assigns one index to each distinct opaque handle, lowers finite
scalar sums/products to balanced binary trees, and represents a repeated
identical handle by the same partial atom. It removes **only identical**
common guard handles (restricting equal partial functions by the same
predicate preserves equality) and passes remaining disequalities as
pairs of trees. Unsupported guards, missing indices and size refusals
cannot establish a proof. As with translation, the correspondence of
these handles, scalar semantics and literal entries to their source is
trusted, not any polynomial computation on them.

### Stage 2a as built: numbers-only matrices

`just extract-checking` now takes `core/matrix.rs` through the same locked
Charon/Aeneas run and two cache stages as Gaussian arithmetic and closed
claims. The generated code is in `Verin.Extracted.Checking.Gaussian`.
`checkers/matrices/` calls that Rust code, not a second implementation of
elimination. The constructors in `verin-linear-algebra` remain independent.

**What the theorems say.** In `lean/Verin/Verified/Checking/`, `Storage`
relates flat row-major storage, including its dimensions and canonical
rational coordinates, to Mathlib matrices. It proves the common `build`
loop given a specification for its cell function. `Products` proves the
extracted dot-product sum, rectangular product, identity and natural power.
`Comparison` proves the zero test in both directions, successful equality,
`A X = B` (not uniqueness), `A R = 1`, and the power check. For a negative
exponent `-k` the last check is `R A^k = 1`, not a totalized inverse at a
singular matrix.

`Elimination` verifies the search and update from a frozen matrix. Each
step swaps a nonzero pivot into place, normalizes its row and clears its
column. `Pivot` factors the simultaneous update as a permutation and a
rank-one change to the identity. `rowReduce` (namespace
`Verin.Verified.Checking.Dense`, file `Reduction.lean`) tracks the
invertible left factor and its reciprocal determinant. `Form` in `Echelon.lean`
characterizes RREF rather than comparing with another implementation:
strictly increasing pivots, leading ones in unit columns, zeros before
those ones and zero trailing rows. The pivot minor gives a rank lower
bound and the row support an upper bound. For square matrices full pivot
count forces the identity, otherwise the determinant is zero. No claim
is made about the determinant field for rectangular input.

`Minors` identifies the signed determinant after deleting row `i` and
column `j` with `adjugate A j i`, including an empty minor. `Staircase`
and `MatrixClaims` justify echelon shape and row equivalence, scalar and
matrix comparisons, and nilpotency via the dimension-th power. `Bases`
and `SpaceClaims` prove independence and span: kernel products plus the
rank-nullity count, the input columns at the computed pivots, and a
full-row-rank stack with the same trimmed reduced form. A transformation
certificate additionally checks a nonzero determinant and `T A = R`.

The proofs use the Stage 1 embedding of Gaussian rationals into ℂ. In
`GaussianField`, `productQI`, `detQI` and `reduceQI` also give Mathlib
contracts over ℚ(i) itself (the subfield generated by `I`), including row
combinations in both directions over that field. The basis theorems use
complex spans. Theorems are about returning results, not resource bounds:
interrupts and arithmetic errors cannot yield a positive decision.

**Trusted boundary.** The adapter binds the actual call or certificate to
its data. It must read the right rows, dimensions, guards, literals,
exponent sign and magnitude, indices and scalar or vector outputs. It
checks rectangularity and compatible shapes (including squareness for
inverse and determinant), stacks vectors in claim order, and passes each
required vector, entry or minor to its check, transposing cofactor indices
for the adjugate. It must faithfully compare the returned pivot list or
count with the claim and combine all required checks. The Lean theorems
cover the arithmetic and predicates, not registry dispatch, the decoding
of handles, the adapter loops or evidence bookkeeping. Closed entries and
guards have the [Stage 2b](#stage-2b-as-built-exact-evaluation-of-closed-claims)
contract. Exact acceptance requires no free symbols or sampled functions;
box-dependent decisions and agreement at samples cannot earn `verin_proved`.
The 15 operations in `matrices::ADJUGATE` and `matrices::EXACT` are marked
verified for this exact path. `characteristic_polynomial` requires a
symbolic indeterminate and remains separate and unverified.

### Stage 2b as built: exact evaluation of closed claims

`just extract-checking` extracts `core/closed.rs` together with Stage 1
into `Verin.Extracted.Checking.Gaussian`. It uses the same extraction lock,
source and LLBC cache entries, and arithmetic linkage. The proofs below are
in `lean/Verin/Verified/Checking/` and apply to the generated functions.

**Adapter contract.** `checkers/closed.rs` reads the actual claim or raw
construction step, including conditions and guards. Trust the kernel views,
builtin IDs, argument order, normalized literal values, and the association
of the expected value and the result with the claim. The adapter and Lean
translation share `scalars::AtomTable` for handle identity. Literal IDs index
a separate table of rationals. An opaque `Kind::Atom` can denote *any*
partial complex value; the evaluator declines to infer even its definedness.
There is no sign oracle. Expansion of a shared DAG is bounded by 8192 handle
visits and a depth budget of 64 (also charged for folding argument lists).
Exhaustion refuses the whole exact check. Native root search proposes a
normalized rational, not a fact about its value.

The checker uses a specialization of the translation syntax, not a change
to the replay wire format. `ClosedKind` (Rust alias `Kind`) has binary
arithmetic, comparisons, Booleans, an undefined leaf and a lazy conditional.
The adapter folds sums and products, swaps operands for `>` and `≥`, and
lowers guards, Boolean connectives and ordered piecewise branches to
conditionals. These syntactic readings are trusted. `Translation.lean`
proves denotation agreement with `Translation.sourceDenotation` on the
common literal, binary arithmetic and power fragment with matching IDs.
`comparisonAgreement` uses the same Mathlib relations and spells out how a
missing operand (`none` in the translator) becomes false for an ordinary
comparison but undefined in a piecewise test. In particular `≠` is not the
negation of a possibly undefined equality.

**Proved.** `eval_sound` and `truth_sound` interpret exact numbers in ℂ and
exact decisions as propositions. `Undefined` proves absence of a value;
`Unknown` proves nothing. Arithmetic uses principal `cpow` with
`Verin.Rules.PowerDefined`, including `0^0 = 1` and the positive-real-part
rule at zero. Nonzero bases use real rational exponents fitting the Stage 1
interface; roots and integer powers may decline. `Arithmetic.lean` and
`Power.lean` extend Stage 1 to returning calls using the rational partial
correctness proofs, so soundness needs no global workspace or readiness
premise. `Progress.lean` separately composes Stage 1's success bounds.

`closed_claim_sound` covers every `eval_property` answer of `Ok(true)`:

- An equation or step has true conditions and both sides have the same
  defined value. This implies the required conditional equality.
- `Assume` also accepts a false condition with an undefined result.
- `Value` confirms a defined result equal to the supplied Gaussian number.

These are partial correctness theorems under representation invariants,
not completeness guarantees. They hold for every interpretation of atoms,
even those in unchosen branches. No sample, declared-function application
or enclosure supplies an exact value. Registry functions and set membership
outside this syntax can still be tried numerically.

**Verdict boundary.** Only this dispatcher can upgrade closed scalar
sampling for `simplify`, `assume`, `replace_matching`, claims and steps.
The sampler still refutes incorrect results. The entire box pass is numerical,
even if a guard selects a rational literal. Other closed point checks,
including matrices, use extracted values and guards but have separate
property logic. Finite jet centres and Stage 6 targets use the evaluator;
`limits/rational` also uses `Value` for its native comparison. A jet pass
with enclosures cannot give exact evidence even at zero radius. The exact
sine/cosine seed at zero has its own `sineCosineOk` theorem. This does **not**
prove the leading-term methods, Taylor recurrence, matrix operations,
structural equality or separate polynomial and Euler shortcuts. Those are
not Stage 2b decisions; no whole operation gains `Checks::verified` here.

### Stage 3b as built: strict polynomial reading

`core/reading.rs` reads the Stage 2b tree into a numerator, a denominator,
and a tree of nonzero obligations. The native checker uses this same Rust
core; `just extract-checking` links its Lean translation to the Stage 1
arithmetic and Stage 2b evaluator. `Verin.Verified.Checking.Reading.reading_spec`
proves that a successful read preserves both value and domain for arbitrary
partial atoms. The atom-definedness condition is separate: an atom can
cancel out of the polynomial without becoming defined. Raising to zero
keeps the base's domain; a reciprocal of an identically zero polynomial
is declined. Nonzero obligations and denominators are nonzero *as
polynomials*, not necessarily at every point.

`Verin.Verified.Checking.Reading.radical_spec` proves that the extracted
constant-radical reduction preserves the expanded polynomial's value under
`r^d = a`; the principal complex power satisfies this relation for positive
`d`, even on the branch cut. The adapter still selects the atom and supplies
the coefficient expansion. The trigonometric and hyperbolic reductions are
not part of this theorem.

The contracts are parameterized by polynomial evaluation and the returning
operations in `AlgebraSpec` and `ShiftSpec`. Stage 3a proves the pair operations,
cross products and comparison of zero sets. The exact identity path uses
the verified pair dictionary above. Other
clients of the reference-map dictionary and coefficient extraction for
radicals remain separate.
The kernel adapter is still trusted to lower handles, bind literal and atom
indices, and pass the right guards and domain checks. Stage 4a's Euler
adapter shares the fraction operations but not the tree-level proof. This
stage changes neither evidence levels nor the meaning of `lean_certified`.

### Stage 4a as built: Euler identities

`core/euler.rs` is the executable part. `Verin.Verified.Checking.Euler`
proves two contracts for its extraction:

- `euler_read_spec`: a successful `form` returns a numerator, denominator,
  obstruction product and unit. Under the coordinate substitution, the
  source denotes `z` exactly when the obstruction is nonzero and the
  quotient equals `z`. On that domain the denominator cannot vanish. The
  unit is nonzero everywhere.
- `euler_identity_sound`: a successful `proves` returning `true` implies
  the two guarded sides have identical partial values for **every** finite
  complex assignment. This includes singular points, not just values at
  which both sides are already defined. The only input validity conditions
  are canonical Gaussian numbers in the trees and lattice proposal.

Block `j` holds `x`, `exp(x/D)` and `exp(I*x/D)` at indices `3j`, `3j+1`
and `3j+2`; block zero takes `x=1` for affine constants. `linear_ok`
propagates a Gaussian scale through sums and nested literal multiples.
Each signed frequency is checked as an integer after scaling; the lattice
proposal does not have to be minimal or even right. A zero proposal or
fractional mode cannot succeed. The two monomials represent the positive
and negative modes, and never vanish under this substitution. `wave_ok`
proves the actual `exp`, `sin`, `cos`, `tan`, `sinh`, `cosh` and `tanh`
formulas, with explicit cosine and hyperbolic cosine pole conditions.

The fraction rules retain inverted bases, even through a zero power.
`inspect` includes both sides of each unshared disequality and their cross
difference. Instead of stripping coordinate factors in the adapter, the
core multiplies both obstruction products by the same product of wave
units. `Identity.identity_sound` compares these products; the common
factor is nonzero at every specialization and drops out of the resulting
domain equivalence. Resource bounds or a missing divisibility witness can
still decline a true identity.

`checkers/polynomial/euler.rs` maps handles or a recorded call to the typed
trees. It is trusted for finite scalar symbol facts and consistent indices,
function tags, literals (including `I`), signed integer exponents, scalar
regrouping and matching common guards. It proposes `D` using path products
and least common multiples. It neither rewrites waves nor proves any
nonvanishing assertion. The exact Euler branches of `simplify`, the
`rewrite_chain` ending and `check_step` use the extracted verdict. The
last proves the stronger unconditional identity, hence also the step under
its recorded conditions. Sampling and the independent proof exporter are
not part of these theorems.

### Stage 4b as built: algebra certificates

- **Lifted definitions.** `Lifted.lifted_definitions_spec` proves that
  returning `true` from the extracted checker gives the same meaning before
  and after substitution, for every interpretation of leaves, ordered calls
  and commutative calls, with a regrouping law for addition and scalar
  multiplication. Commutative arguments are interpreted as a multiset;
  the sorting comparator is not trusted for soundness. The adapter assigns
  injective leaf/tag IDs, identifies the commutative builtins and guard sets,
  and attests scalar facts for multiplication (matrix products stay ordered).
  It checks that definitions bind distinct fresh symbols that are absent
  from the input and refer only to earlier bindings. The core does not call
  expression construction. It bounds unfolding and flattening and does not
  certify equality that requires algebraic normalization beyond the stated
  argument laws.
- **Degree.** `Algebra.degree_spec` proves that the checked order is greatest
  among nonzero coefficients. The adapter projects monomial orders and must
  cover every nonzero coefficient. It supplies a separate witness of actual
  nonvanishing at the top order: independence for symbols, or a value or an
  enclosure excluding zero for the other atoms. Exact radical reduction is
  unchanged; the checker does not infer value nonvanishing just from a formally
  nonzero coefficient (R1).
- **GCD and pseudo-division.** The extracted cores check both multiply-back
  identities, the Bézout identity when supplied, and the scaled division
  identity with its strict remainder bound. The short division case checks
  that the quotient is zero. The Lean theorems use Stage 3b's `AlgebraSpec`
  plus sound formal equality. The adapter packs the operands with the Stage
  3a atom numbering and uses its extracted Gaussian-pair arithmetic for sums,
  products, and positive powers. It attests that packing and canonical storage
  equality preserve formal polynomials; it does not equate an opaque atom
  with an independent symbol. Integral content and the leading quadrant (R2), or the
  separate coprimality decision when no Bézout witness is supplied, are still
  adapter obligations. The division adapter supplies the actual input degrees,
  the leading coefficient and the output guard set; the formal remainder degree
  is only an upper bound, so related atoms can lower it without accepting a
  remainder of excessive degree.
- **Sylvester certificates.** `Sylvester.determinant_spec` proves the
  extracted rectangular shifted-row layout, polynomial last-column
  evaluation or coefficient selection, and determinant by the Stage 2a
  Gauss–Jordan theorem. This gives exact Gaussian resultants and subresultant
  coefficients, and is the shared determinant path at sample points.
  `subresultant_coefficients` justifies reassembly by linearity in the last
  column. The extracted discriminant finish checks nonzero leading coefficient,
  division, and the triangular-exponent sign. The adapter selects degrees and
  subresultant indices (R1), builds derivative coefficients `i f_i`, supplies
  dense canonical Gaussian coefficient data, and checks the output and guards.
  Agreement at finitely many sample points still gives numerical evidence only.

- **Symbolic Sylvester certificates.** `Bareiss.determinant_spec` proves
  the extracted fraction-free elimination against Mathlib's `Matrix.det`
  over `MvPolynomial (Fin n) ℚ(i)`. In a trailing matrix of size `k + 1`,
  multiply the returned answer by the previous pivot to the power `k` to
  recover that matrix's determinant. Each successful exact division gives
  its entry's multiplication equation from Stage 3a; the determinant of a
  block-triangular elimination multiplier gives the induction step. The
  proof covers the swap sign and the all-zero pivot column, and never assumes
  a pivot polynomial is a unit. `Bareiss.sylvester_spec` connects that result
  to the shifted coefficient rows, and `Bareiss.discriminant_spec` checks
  the sign and exact division by the leading coefficient. The adapter still
  supplies the atom numbering, polynomial packing, formal degrees, derivative
  coefficients, and guard checks. The Gaussian fast path is unchanged. An
  oversized matrix or unsuccessful bounded exact computation falls back to
  sampling; it does not acquire exact evidence.

The degree and lifted operations are marked `verified`. No whole-operation
`verified` flag is set for resultant, discriminant, subresultants, or the
legacy standalone gcd and remainder checkers. Legacy exact verdicts for those
standalone checkers are outside the scope of the `gcd_cofactors` and
`pseudo_division` certificate theorems.

### Stage 5 as built: first derivatives and primitives

`core/derivative.rs` differentiates a scalar reading, not an engine
expression. Block 1 varies, the other scalar symbols are parameters, and
block 0 still denotes one. The extracted rules differentiate numerator
and denominator by the quotient rule, propagate the signed frequency of
an affine wave, use the `exp`, `cos`, `-sin` derivative table, and apply
the chain rule to nested waves. A non-affine argument has its own Euler
block for its **point value**. The chain factor is computed recursively,
not inferred from that block. A `log(u)` slot similarly names its value,
but the slope is `u′/u`. No engine differentiation, normalization or
construction is used to derive an exact answer.

In `Verin.Verified.Checking.Derivative`, `analytic` proves `HasDerivAt`
for the independently defined source function and `locally_defined`
shows that the strict nonzero conditions hold in a neighbourhood. These
conditions include the bases of negative powers and all nested poles,
even if a factor cancels. `value_ok` and `slope_ok` prove that the actual
returned Euler terms have the corresponding point values, including at
zero bases of nonnegative integer powers. `needs_ok` checks that satisfying
the returned `Needs` tree puts every logarithm argument in the slit plane.

The two claims deliberately have different domain requirements:

- `derivative_sound` uses `Euler.euler_identity_sound` (hence Stage 3's
  `Identity.identity_sound`). It proves **existence** of a value of the
  guarded answer and equality with the derivative at every regular source
  point satisfying the slits. The core restricts the answer to the slope
  domain by testing the strict zeroth power of the slope against zero.
  The answer may extend across a pole, but cannot introduce a new hole.
- `antiderivative_sound` uses Stage 3's cross-product theorem with the
  nonzero denominators supplied by both readings. A primitive need only
  differentiate back where the integrand is defined and the primitive's
  guards and domain hold. In particular a primitive may extend through a
  removable hole of its integrand. This is not a theorem of existence on
  a whole interval. The old empty-domain precheck remains a veto only.

`checkers/polynomial/euler/derivative.rs` shares the handle decoder and
lattice proposal with Stage 4a. It is trusted for the same scalar facts,
operator and literal decoding, binding of the differentiation variable,
slot correspondence and guard handles. Negative integer powers lower to
reciprocals. Source guards are assumptions; unshared candidate guards
must pass the Euler check. A positive fact, a strict positivity assumption
or the matching explicit source exclusion of `NonpositiveReals` suffices
for a slit. A nonzero test alone does not. For the **direct complex**
logarithm only, `direct_log_sound` shows that differentiability itself
excludes the cut, so a matching cut guard on the answer is justified.
This does not extend to a composite or a real path along the cut.

Both operations and their bound certificates use these checks. The
`taylor_at_points` fallback (including higher orders, guarded matrices, `log|u|`,
and unsupported powers) can refute but cannot award `verin_proved`.
This does not change `lean_certified`.

### First matrix derivatives and Jacobians

The same extracted `core/derivative.rs` now checks an entire rectangular
`Grid`. `derivatives::exact_grid` lowers unguarded entries in row-major
order. For a Jacobian the source must be a vector, either orientation;
row `i` uses function `i` and column `j` varies the `j`th declared symbol.
For the derivative of a matrix the source has the same shape and every
entry varies the same symbol. Each cell has its own coordinates, with
that symbol at slot one. No engine derivative is used to check a cell.

`Derivative/Grid.lean` proves `grid_sound`: success requires precisely
rows times columns entries, each correct. Checked multiplication and
countdown reject overflow, missing and extra entries. `cut_free` discharges
only trees with no slit obligation. `Presents` is the decoder contract:
at a source point the selected slot denotes the requested coordinate, the
input represents the appropriate slice wherever defined, and a value of
the encoded answer represents the corresponding result entry. It does not
assume any answer is defined. `jacobian_sound` gives every partial along
`Function.update x j z`; `matrix_derivative_sound` gives `HasDerivAt` of
the whole matrix-valued map in the product norm. Neither needs to infer a
total derivative from mere existence of partials.

The proof path accepts 1–128 cells (a recursion bound). A guard on the
matrix, a logarithmic slit, an applied variable, or any unsupported cell
leaves the entire claim to the numerical fallback. A mismatched rectangle
fails. Both the operation checker and bound certificate use this path.

### Stage 6 as built: series and limit jets

`core/jet.rs` is the extracted comparison, shared by `series_expansion`
(`taylor_coefficients`) and `limit` (`limit_leading_terms`), including
bound certificates. It does not call the producing engine. The Lean modules
are in `lean/Verin/Verified/Checking/Jet/` (namespace
`Verin.Verified.Checking.Jet`). These are partial correctness theorems about
successful returns, not guarantees that all true statements pass.

**The series statement.** Use `t=x-a` on a punctured complex disk, `x-a`
or `a-x` positive on the right or left, and `1/x` or `-1/x` positive at
`+∞` or `-∞`. Put `z=t^(1/d)` (principal), `L=log t`. With `P` the
stored dense sum, `expansion_sound` concludes eventual definedness of
both readings and

```
f - P =O (‖t‖^order · ‖log t‖^logs)
```

on the stated path. This is the norm convention of `SeriesError` and
`SeriesRight`. The order is **exclusive**, strictly greater than `up_to`;
this is not little-o, analytic continuation, or an assertion about the value
at the centre. Parameters are fixed, not uniform in a varying parameter.
`series_sound` proves the result for the actual extracted input trees;
`series_path_sound` specializes the scale to the principal chart, proving
that every fixed log power grows more slowly than any negative power.

- The checker works on nonnegative integral degrees after clearing a common
  Laurent factor `z^j`. At requested tick `k` the printed order is `(j+k)/d`.
  A `Tail n` is O(z^n L^N) for *some* natural N. `Sparse`, `Product` and
  `Read` prove addition, convolution, collecting like keys and cancellation
  with this invariant. `Remove m` requests m extra degrees and rejects any
  surviving lower terms. The final subtraction keeps precision `k+1` and
  inspects **all** terms of degree k for excess log powers. For example,
  `x² log² x` at zero fits `O(x² log² x)` but not `O(x²)`.
- `Taylor` proves the returned coefficient recurrence against the finite
  Mathlib sums for exp(u) and log(1−u). `Composition` uses Stage 5's
  `Derivative.analytic` on a neighbourhood to bound the effect of an
  unknown tail via strict differentiation, and Mathlib remainder bounds
  for the polynomial argument. `fits` forces the argument u to vanish.
  In particular, a proposed unit `b/(c z^m)` must tend to one, even when
  the denominator of the original expression vanishes at the point.
  Logarithms of units are eventually off the slit. A pole or branch at the
  centre is allowed; the proof needs a punctured neighbourhood only.

**Limits.** `finite` evaluates the actual answer with Stage 2b `closed::eval`
and compares the scaled input against that constant to O(z), with d=1.
`pole` requires a positive proposed order p, checks the sign or nonzeroness
of c using Stage 2b `truth`, and verifies `z^p f = c + O(z)`. No native
valuation, zero test on boxes, or native leading coefficient is trusted.
`limit_sound` and `limit_pole_sound` prove `Filter.Tendsto` for those calls;
`finite_limit_sound` and `infinite_limit_sound` transfer the results to the
decoded function, including its domain. For every pole the modulus tends to
infinity (`Bornology.cobounded ℂ`); in a signed direction the real part also
tends to `atTop` or `atBot` on a positive coordinate. The left coordinate
reverses odd powers, including the corresponding sign change at −∞. A
complex two-sided pole has no signed assertion. A real two-sided pole needs
**both** oriented checks: equal signs give the common infinity, opposite
signs witness `no_limit` with the two specified sides of the same problem
(`both_sides_sound`).
A literally unchanged `limit(...)` still claims only reflexivity (B7), not
convergence. It must repeat the input, variable, point and side exactly.

**Fragment and adapter contract.** `series/exact/chart.rs` reads rational
centres (also the signed reciprocal charts), rational literals, the bound
variable and at most one other scalar symbol, sums, products, nonzero
integer powers of magnitude at most 64, and exp/sin/cos/tan with vanishing
arguments. It reads log and non-integral powers around a checked unit with
leading scalar one; other nonzero leading scalars are allowed for integral
reciprocals. Variable exponents use `exp(exponent · log(base))` where the
product tends to zero. Polynomial coefficients may contain powers of the
local log (at infinity `log(±x) = −L`). All exponents used must land on
the selected lattice: d is the largest denominator among the stored powers
and order, at most 64. Limits use d=1, no parameters or input guards;
finite points use the sparse reader for pole proposals, and at infinity
the existing univariate rational reader proposes the result. The header,
reader and arithmetic budgets can decline earlier: 512 handle visits,
64 input depth and fan-in, 96 stored coefficients on the proof path,
absolute shift and shift differences ≤256, insert search fuel 128,
Taylor precision ≤128 ticks including extra degrees. The native hint
reader also has independent precision and work limits.

As in Stage 5, Lean does not implement `Ctx::view`. Rust must bind the
payload, decode scalar tags, variable identities, side and real-path facts,
integer lattice indices, literal values, power/guard syntax and log basis,
and wire the two compared trees to the correct handles. The precise
interface is `Reads`: given the regularity **proved by the check**, the
original partial expression is defined and equals `z^j` times the tree on
the path. `Decode` and `Unit` give compositional rules for the shifts,
products, Euler formulas and principal powers. An integer power doesn't
split a principal log across arbitrary factors. For a nontrivial principal
split one needs a positive ray, or valuation **one** and a real polynomial
in the two-sided case. `Branch.simple_log` uses the checked unit limit to
identify the slope and strict differentiation against the conjugate to
justify the latter split even for tangential approaches. Real coefficients
in just a *prefix* would not suffice. This boundary is not a proof of the
kernel parser, the header packing or the Rust adapter itself.

**Outside the proof.** Native `series/{jet,exact}.rs` remains useful for
valuation proposals, wider symbolic comparisons, refutation and the public
`exact_leading` helper. Neither its agreement nor the older forward-mode
Taylor/box path can grant `verin_proved`, even at a closed centre or zero
box radius. Such checks are at most `numerically_checked`; insufficient
precision, unresolved cuts, unsupported shapes, declared functions and
guards can instead give no decision. In particular `log(x)` at 2 still uses
boxes; `exp(x)` at zero now has a separate exact proof. There is no general
Gruntz, oscillation or varying-parameter theorem here.

**Separate Lean replay.** `src/lean/series.rs` and `series/leading.rs` are
unchanged. They generate proofs for *individual* claims (including leading
terms for limits), proving their own branch and error obligations, with
`exact_leading` only proposing a term. That can give `lean_certified`.
Stage 6 instead proves the extracted algorithm once and requires no Lean
process at check time. The two fragments need not coincide.

## Risks

- **Unsound today** (top of page). The pattern behind B1 to B3 and B9 is a
  shortcut that says "decided" on data the decision does not cover: a zero
  polynomial counted as a nonzero constant, atoms whose definedness is
  forgotten, declared functions treated as closed values, or a claim never
  compared with its payload. Stating the Lean theorems first, as partial
  denotations with partial atoms, would have exposed each of these, so state
  each theorem before porting its code.
- **Engine operations inside checkers.** The former `solutions.rs` (`substitute`,
  `expand`, `cancel`, `together`, `is_in_ideal`, `degree`, `derivative`,
  `gcd`), the former `antiderivative.rs` path (`derivative`, and engine normalization), and
  `lifted.rs` (`construct`) make the engine part of the trust base. Proving
  the checker core proves nothing about those calls. Stage 0 fences them, and
  stages 4b and 5 replace the lifted and antiderivative calls. The solutions
  core above replaces the remaining solve calls.
- **Adapter trust.** The adapter is still trusted: atom identity, literal
  values, declared sorts, and sign facts. Keep it shared with the Lean
  translation's adapter so there is one contract to audit, and keep its
  output small enough to print and diff in tests.
- **Semantics mismatch with Mathlib.** `cpow` is total in Mathlib
  (`0^(-1) = 0`, `log 0 = 0`, `tan` at poles), while Verin has no junk
  values. Every theorem must go through `sourceDenotation` with
  `PowerDefined` and the pole conditions, never through a total function.
  Guards with partial operands are False in the evaluator (`truth.rs:93`), and
  that must match `sourceProp` returning `none` (which the translation
  refuses). This is the one place the two semantics differ today, and it
  should be settled in Lean once.
- **Box-decided branches.** In the box pass a guard, a piecewise condition,
  or a comparison like `pi > 3` can be decided by boxes, and the final exact
  equality still counts as exact (`sampling.rs:91-95`). This is sound only if
  the enclosures are, and they are not extracted (`elementary-functions` is
  partly extracted, and the registry hooks are not). Fix it as part of 2b by
  tracking `used_boxes`.
- **Integer overflow.** Release builds wrap (no `overflow-checks` in the
  workspace profiles). Aeneas models wrapping as failure, so extracted code is
  safe, but the remaining native code is not (B5). Turning on
  `overflow-checks` for `verin-checking` in release is a cheap, measurable
  fence (benchmark veto as usual).
- **Aeneas coverage.** No `BTreeMap` or hash map model; `Vec::pop`,
  `truncate`, `unsigned_abs`, and the `Ordering` helpers are opaque.
  Iterators and closures need rewriting. The restructurings above avoid all of
  them. Recursion over the DAG through `Ctx` is not extractable, so the
  adapter must materialize a tree. For very shared DAGs that tree can be
  exponentially larger, so the adapter refuses above a node budget (already
  the pattern: `MAX_NODES` in `euler.rs`, `MAXIMUM_TERMS` in readings).
- **Proof dependencies.** Stage 3a needs multivariate contracts that are still
  open. If they slip, prove the Gaussian polynomial operations directly on a
  simple sorted-list model (the old checker's own design) and swap later.
- **Performance.** Pair-of-rational-polynomials Gaussian arithmetic and a
  materialized tree may cost more than today's code. Exact checks run by
  default, so measure with `just bench --compare`. A native fast path may stay
  with a property test against the core, provided that only the core's answer
  can grant `verin_proved`.
- **Vacuous antiderivatives.** The antiderivative claim reads "where `f` is
  defined, `F`'s guards hold, and `F` is differentiable, `F′ = f`". A nowhere
  defined `F` (anything containing `D^(-1)` with `D ≡ 0`) satisfies it for
  every `f`. The claim should also require `F` to be defined wherever `f` is,
  except on a stated exceptional set. This is a specification question, so it
  goes to the integration design.
- **Zero-radius boxes become exact.** `limits/jets.rs:66-76` turns
  zero-radius boxes into exact values. This is sound only if every enclosure
  that returns radius 0 is exact (B13 depends on it). The exact evaluator in
  2b must not accept them.
- **Scope creep in theorems.** Derivative soundness over ℂ versus ℝ, branch
  cuts of `log` and fractional powers, and piecewise boundaries each add
  hypotheses. Keep the first theorems narrow (rational functions plus
  `exp`/`sin`/`cos` with linear arguments) and let the checker return "not
  decided" outside them.

## Open questions

1. **Transition evidence** (above): keep `verin_proved` for unextracted
   checkers, with the trust listed in the trace, or demote them?
2. **Solve's meaning (resolved).** `verin_proved` requires set equality.
   Member-only checks get at most `numerically_checked`.
3. **Unevaluated results.** Should an unevaluated `limit(...)` or `solve(...)`
   result carry `verin_proved` at all? It claims nothing beyond `e = e`, and
   only when its arguments are the problem's (B7).
4. **Non-elementarity.** `derivatives/obstruction.rs` proves that integrals are
   not elementary. Its soundness theorem needs Liouville/Risch structure
   theory, which Mathlib does not have. Proposed: prove the algebraic lemmas
   of its three cases over the extracted `RationalPolynomial`, state
   Liouville's theorem as one named, audited hypothesis rather than an axiom
   in the trusted library, and label the evidence so that it shows the
   hypothesis. Do not schedule this before stage 6.
