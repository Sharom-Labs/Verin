# Which construction rules have a Lean proof?

Status: census and proposal (2026-12-30), from reading the source, the helpers that build outcomes, and the cited statements in `lean/Verin/Rules`. Line numbers are those of commit a3dec6400.

**Counts.** 197 places in rules return a changed expression: **89 proved**, **22** cite theorems that say less than the step does, **47** cite nothing, **11** only spell a definition, and **28** can't be stated in Lean yet (12 rounded numbers, 14 infinities, 2 units). Besides these, the kernel itself makes 8 kinds of change and records none of them, and no fact is ever tied to a theorem.

**Status**: *proved* (cited theorems state the step with its conditions, if need be used repeatedly), *less* (they say less), *none* (no citation), *definition*, *not yet* (no Lean meaning yet). **Use**: 1 almost every expression, 2 everyday, 3 special functions and sets, 4 rare; this is a judgment, not a measurement. Paths are below `crates/`; `core` is `core-functions/src`, `elem` is `elementary-functions/src`.

| Use | Where | What changes | Status | Theorem, gap, or what Mathlib has |
|---|---|---|---|---|
| 1 | `kernel/src/ctx/construct.rs:366` | flatten nested associative calls | none | `addFlatten`, `multiplyFlatten` exist but are never cited; nothing for `And`, `Or`, matrices. Mathlib: `List.sum_append`, `List.prod_append` |
| 1 | same, `:447` | sort arguments; move scalars past noncommuting factors | none | `addSwap`, `multiplySwap` (two terms), never cited. Mathlib: `List.Perm.sum_eq`, `List.Perm.prod_eq`, `List.Perm.prod_eq'` |
| 1 | same, `:430` and the break after ordering | drop 0 and 1; empty or single call | none | `removeZero`, `removeOne`, `emptySum`, `emptyProduct`, `singletonSum`, `singletonProduct`, never cited |
| 1 | `kernel/src/ctx/leaves.rs:32` | rational with denominator 1 becomes an integer | none | `rationalInteger`, never cited |
| 2 | `construct.rs:395`, `:294`, `guards.rs:74` | move guards of arguments to the result, merge, sort, drop true ones | none | the recorded step carries the conditions, but no theorem is named; easy to state with `Option` |
| 2 | `guards.rs:11` | rewrite siblings under a guard | none | own rebuilds are recorded; the replacement itself is not |
| 2 | `construct.rs:405` | drop display-only wrappers | none | definition |
| 2 | `construct.rs:723`, `operators.rs:161` | apply a lambda, function value, or operator | none | definition (beta reduction) |
| 1 | `core/add.rs:242,449,470,471,472`, `core/lib.rs:147,148` | collect like terms | less | `collectTerms`, `rationalAdd`, `eraseTerms` are for two adjacent terms; regrouping isn't cited |
| 1 | `core/multiply.rs:148,398` | multiply numbers, merge equal bases | less | `rationalMultiply` takes two; dropping a coefficient 1 uncited; `squareFactor` says `x*x = x^2` but is cited for `x*x*x = x^3`. `mergeList` has the right form |
| 1 | `core/multiply.rs:296` | `0*t = 0` | proved | `zeroProduct`, `eraseProduct`, and domain theorems |
| 1 | `core/power/mod.rs:27,50,58,71,79,117,165,239` | `E^u`, `x^1`, `x^0`, `0^a`, `1^a`, integer powers, towers | proved | |
| 2 | `core/power/mod.rs:38` | `f(x)^1` where `f(x)` may be infinite | less | `exponentOne` is for complex values |
| 1 | `core/power/radical/mod.rs:43,78` | canonical radicals, `12^(1/2) = 2*3^(1/2)` | less | `positiveProductPower` splits two factors; the regrouping isn't cited |
| 2 | `core/power/minus_one.rs:27,94`, `core/power/negative.rs:25` | powers of -1 and of negative bases | proved | |
| 2 | `core/piecewise/mod.rs:102,112` | simplify branches | proved, less | `:112` also drops branches after a literal `True` uncited (`piecewiseEndTrue` states it); that a test is true or false isn't cited |
| 2 | `core/factorial.rs:74,164` | `n!`; `n!/m!` | none | Mathlib: `Nat.factorial`, `Nat.factorial_mul_ascFactorial` |
| 3 | `core/kronecker.rs:39` | Kronecker delta of numbers | proved | |
| 3 | `core/multiply.rs:449` | product of operators is composition | definition | |
| 2 | `core/infinite/sum.rs:76,84`, `product.rs:89,92`, `power.rs:32,36,59,63,77,104,111,132,145`, `elem/infinite.rs:141` | arithmetic and functions at infinity | not yet | cites limits; Lean expressions have no infinities. `power.rs:59` cites a statement about `+oo` for complex infinity too, `:63` one about finite numbers |
| 2 | `core/add.rs:173`, `core/multiply.rs:259`, `core/power/mod.rs:41`, `elem/exponential.rs:24`, `logarithm.rs:27`, `hyperbolic.rs:33`, `trigonometric/mod.rs:68`, `complex_parts/{magnitude.rs:52,parts.rs:81,phase.rs:56,conjugate.rs:38,sign.rs:39}` | arithmetic on rounded numbers | not yet | no Lean meaning for a rounded number; uncited |
| 4 | `core/add.rs:178`, `units/src/tag.rs:89` | temperature differences; drop a redundant quantity kind | not yet | no Lean model of units; uncited |
| 2 | `elem/roots.rs:13`, `reciprocal.rs:51`, `lambert.rs:57` | `sqrt`; `sec`, `csc`, `cot`, `sech`, `csch`, `coth`; default branch | definition | uncited |
| 2 | `elem/constants.rs:95`, `exponential.rs:37,41,53,70,76,83,90`, `logarithm.rs:46,50,58,63,80,100` | `I`, `exp`, `log` | proved | |
| 2 | `elem/trigonometric/mod.rs:85,89,132,140,149,157,163,219`, `hyperbolic.rs:51,59,62,67,74`, `inverse/mod.rs:44,49,63,71,78`, `inverse/arctan_xy.rs:43,58,91` | special values, periods, parity, inverses | proved | |
| 2 | `elem/complex_parts/`: `magnitude.rs:69,77,88,108,121,126,144`, `parts.rs:97,112,130,140`, `phase.rs:80,100,116`, `conjugate.rs:44,48,86,96,102,108`, `sign.rs:75,93,113,119` | absolute value, parts, phase, conjugate, sign | proved | |
| 2 | `magnitude.rs:155`, `parts.rs:101`, `phase.rs:70,74,145`, `sign.rs:58` | same functions, dropping the argument or a factor | less | conditions are added correctly by `require_defined`, but its domain theorems (`powerDomain`, `logDomain`, ...) aren't cited |
| 2 | `magnitude.rs:133`, `sign.rs:104`, `parts.rs:198` | pull out a sign or real factors | less | distributing -1 over the sum, or regrouping factors, isn't cited |
| 3 | `elem/gamma.rs:58,86,105,145`, `bessel.rs:22,60,79,92`, `integrals.rs:16`, `error_functions.rs:24,68,104`, `zeta_notation.rs:41,48,69,84` | special values and reflections | proved | |
| 3 | `sets/src/finite.rs:70,125,126,127`, `sets/src/algebra.rs:207,225,226,241` | duplicates, unions, intersections, differences | none | Mathlib: `Set.insert_idem`, `Set.union_self`, `Set.inter_self`, `sdiff_self`, `Set.union_assoc` |
| 3 | `sets/src/finite.rs:195` | drop an image's guard already in its condition | none | easy with set comprehension |
| 3 | `elem/orthogonal_polynomials.rs:38,76` | 11 families: end points, expansion | none | dropped conditions (repaired). Mathlib: Chebyshev, Hermite, Bernoulli; steps and end points partly in `OrthogonalPolynomials.lean`. No Legendre (only shifted), Laguerre, Gegenbauer, or Jacobi |
| 3 | `elem/beta_notation.rs:17,40,62,68,74` | `B(1,b)`, integers, end points | none | Mathlib: `betaIntegral_eval_one_right`, `Gamma_mul_Gamma_eq_betaIntegral` |
| 3 | `elem/polylog_notation.rs:15,27,40,62` | orders 1, 0, and negative; `z = 0`, `z = 1` | none | `:15` dropped conditions (repaired). `polylog_one_eq_neg_log` and `polylog_zero_order` are already in `PolylogBranch.lean` |
| 3 | `elem/zeta_notation.rs:77,107` | `zeta(s,1)`; `zeta(-n,a)` | none | `hurwitz_one` is already in `HurwitzBranch.lean`; Mathlib has `hurwitzZeta_neg_nat` only for real `a` in [0,1] |
| 3 | `elem/gamma.rs:186,204,220` | digamma and polygamma at integers and halves | none | Mathlib: `digamma_nat_add_one`, `digamma_one_half`; nothing for polygamma |
| 3 | `elem/hypergeometric_notation.rs:88,103,144` | `0F0 = exp`; value at 0; Appell to Gauss | none | `:103`, `:144` dropped conditions (repaired). Mathlib: `ordinaryHypergeometric_zero` |
| 3 | `elem/elliptic_notation.rs:67,75,81,101` | parameter 0 and 1 | none | provable from Verin's own definitions |
| 4 | `elem/lambert.rs:81,89,97,100` | `W(0)`, `W(-1/E)`, `W(E)` | none | Mathlib has no Lambert W; Verin's brackets give uniqueness |
| 4 | `elem/bessel.rs:186` | half-integer orders, four families | none | Mathlib has the recurrence for `J`, not the half-order values |
| 4 | `elem/lerch_notation.rs:37,43` | value at 0; at 1 a Hurwitz zeta | none | from the defining series |
| 3 | `linear-algebra/src/geometry.rs:280` | component of an explicit vector | none | Mathlib: `Matrix.cons_val_zero`, `Matrix.cons_val_succ` |
| 3 | `algebraic-numbers/src/function.rs:103,111,115` | irreducible factor and new index; radicals; primitive polynomial | none | needs a certificate per case; `isolatedRoot` and `minimalPolynomialCertificate` supply the pieces |
| 3 | `sets/src/derivative_of.rs:151` | order of mixed partial derivatives | none | true only for smooth enough functions, which nothing states. Mathlib: `ContDiffAt.isSymmSndFDerivAt` |
| 3 | `calculus/src/series/reading.rs:69` | read a written series, cut at its order | none | needs the series certificate |
| 2 | `integration/src/function.rs:54`, `discrete/src/lib.rs:91`, `calculus/src/limit/heads.rs:86`, `rewriting/src/table.rs:141,164`, `units/src/quantities.rs:116,131` | named to bound variables; table rows; default sets | definition | uncited |
| 1 | facts: `core/facts.rs`, `core/piecewise/facts.rs`, `kernel/src/ctx/facts.rs` | domains and signs of sums, products, powers, branches, numbers | none | `Facts.lean`, `Membership.lean`, `piecewiseFacts` cover sums, products, powers, and branches; signs of numbers have none |
| 2 | facts: `elem/facts.rs`, `named_facts.rs`, `complex_parts/facts.rs`, `constants.rs` | real, positive, nonzero | none | theorems exist; some are named in comments only |
| 2 | facts: `sets/src/interval.rs` | sign of an interval's members | none | `aboveNonnegative`, `abovePositive`, `belowNegative`, `strictlyAbove` |
| 3 | facts: `core/factorial.rs`, `core/kronecker.rs`, `elem/gamma.rs`, `lambert.rs`, `error_functions.rs` | positive, natural, or real | none | no Verin theorem. Mathlib: `Nat.factorial_pos`, `Real.Gamma_pos_of_pos` |
| 3 | facts: `algebraic-numbers/src/facts.rs` | a root is real, its sign | none | `realRootIsolationCertificate` |
| 3 | facts: units, matrices, geometry, coordinates, infinities, `derivative_of`, patterns | shape, kind, declared sets | not yet | no Lean model, or a declaration |

## What this means

- **Condition lost.** Four rules can drop part of an argument without keeping its condition. A build from 2026-12-23 (same source for these rules) gave `legendre(1/y, degree=0) = 1`, `polylog(0, order=1/y) = 0`, `hypergeometric(0, upper=[1/y], lower=[1]) = 1`, and `gegenbauer(0, degree=1, alpha=1/y) = 0`, all without `y != 0`; `0*(1/y)` keeps it. All 11 polynomial families are affected by reading; seven were run. Appell's (`:144`) is by reading only. Fix: check the dropped arguments first, as multiplication (`guards::preserve`) and `sign` (`require_defined`) do. Since repaired in one place: the kernel compares every changed outcome of a strict function with its arguments ([Guards](construction-and-conditions.md#guards)). That comparison also found the end points of the incomplete beta functions and `gamma_lower`.
- **What a missing step costs.** Lean still checks the final claim, so in the rewrite-chain proofs I found no way for a forgotten citation to certify a false claim. But the claim is about the input *after* construction. If construction changes `beta_function(2, 3)` to `1/12` before the operation starts, no certificate mentions it.
- **Order of work.** First list forms of flatten, sort, identity, collect, and merge: a handful of theorems covers the rows with use 1, except facts and radicals. Then the four condition fixes, wrappers for the theorems already in Verin or Mathlib (factorial, sets, beta, digamma, polylog, Hurwitz, Chebyshev, Hermite), and definitions. Then the rest of use 3 and 4.

## Proposal: a change needs a reason to compile

`cite` returns a token, and a changed outcome can't be built without one:

```rust
#[must_use] pub struct Reason<'c>(PhantomData<&'c ()>);        // private field, no Copy, no Clone
rule.cite(theorems::exponentOne) -> Reason                    // generated constant
rule.definition("sqrt") -> Reason
rule.unproved("beta at integers") -> Reason
RuleOutcome::replace(reason, e)   // also rebuild, canonical; Keep needs none
```

- `Replace`, `Rebuild`, and `Canonical` get a private field, so only these constructors build them. The 125 places that cite today (infinities included) pass the token on; the other 72 must name a reason.
- The kernel records every changed construction. The record holds theorems, definitions, or `unproved:` names, like `osr-unproved:` for integration rules. A chain with an unproved step can't reach `lean_certified`.
- The kernel's own changes set bits while recording and add their list theorems to the same record.
- Theorem names become constants generated with `known.rs`, so a wrong or removed name doesn't compile. The same script writes the list of `unproved` names, which a test compares with the file.
- **Cost.** The token has size zero, and recording off stays one branch per reason, as `cite` is now. Places that had no citation gain that branch. This has to be measured (instructions, on ordinary construction) before landing.

What can still slip through, and what catches it:

| Slip | Caught by |
|---|---|
| Wrong or weaker theorem | replay every rule's example in Lean, one step at a time, with only the cited theorems allowed; a test requires an example per reason |
| Condition left out | the same replay, with an argument such as `1/y` in every position: Lean must prove the output's domain equal to the input's |
| One reason for a rule with several cases | an example per case; the numeric step check on random values |
| Hooks and helpers returning a bare expression | their caller must give a reason, so at worst `unproved` |
| Wrong fact | not solved by the token. Give each facts rule a list of theorems, record the facts a step used, and check stored signs and domains against enclosures |
| Input changed before the operation | record construction of the input too, or state in the certificate that it starts from the constructed input |

Questions: whether the certificate should cover the input as typed, and whether the order of mixed partial derivatives should require declared smoothness.
