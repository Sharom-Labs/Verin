# Lean checkers for certificates (proposed 2026-12-31)

The Lean files are compiled and audited. Verin emits none of these
certificates yet, so no result counts as proved because of them.

Many algorithms give a certificate next to their answer: cofactors, multipliers,
squares, a chain of remainders. This page is about the Lean side: for each
kind a statement, a check that Lean's kernel computes, and a theorem that the
check is enough. The files are in `lean/Verin/Certificates`.

This differs from the two other ways to Lean. A
generated proof names one theorem per step, which is
best for small claims. An [extracted checker](checker-extraction.md) proves
that Verin's Rust checker is right. Here the certificate itself goes to Lean,
so neither the search nor the Rust checker has to be trusted, and the
size of the proof term doesn't grow with the computation.

## How a check works

`h : check certificate = true` is proved by `by decide +kernel`, and the theorem
takes `h`. No `native_decide`: the compiler stays out of the trusted base, and
`lean/Verin/Audit.lean` refuses its axiom. That a check succeeds is enough for the
statement. That it fails means nothing.

- **Integers only.** The kernel computes with `Int` and `Nat` literals
  directly, but unfolds every operation of `Rat`. So the emitter multiplies an
  identity by its common denominator and gives that as `d`, and the
  check demands `d ≠ 0` (or `0 < d` for an inequality).
- **Structural recursion** on lists, no well-founded recursion and no arrays. The one
  exception is Mathlib's `powMod`, which recurses on the exponent divided by 16;
  Mathlib's own Lucas certificates have the kernel evaluate it too.
- **Multiply back.** No check divides, factors, or searches.

Identities use `Sparse`, a list of `(coefficient, exponents)`.
`Sparse.value v p` is its value in any commutative ring where variable `i` is
`v i`. With numbers for `v` a theorem is about one point, with `v = X` it is about
polynomials, and with functions it is about functions. Terms in decreasing
lexicographic order are fast, but any order is correct. `Univariate`, a list
of integers with the constant term first, serves where a degree is needed.

## What there is

| Certificate | Check | Theorem | Needs |
|---|---|---|---|
| Ideal membership, `d p = Σ qᵢ gᵢ` | `checkMembership` | `membership`, `vanishes` | a ℚ-algebra; for zeros a domain of characteristic zero |
| A power of `p` in the ideal | the same, for `power p n` | `radicalMembership` | |
| `1` in the ideal | the same, for `one` | `wholeRing`, `noCommonZero` | |
| `p = 0` at all zeros, with a variable for `1 / p` | `checkVanishes` | `vanishesAtZeros`, `emptyCase` | |
| Equal ideals | `checkContained`, both ways | `equalIdeals` | |
| Farkas vector | `Linear.checkInfeasible` | `Linear.infeasible` | a used strict inequality when the bounds add up to zero |
| Dual solution | `Linear.checkDual` | `Linear.dualBound`, `strictDualBound` | |
| Optimal point and dual | `Linear.checkOptimal` | `Linear.optimal` (`IsGreatest`) | |
| Point and ray | `Linear.checkUnbounded` | `Linear.unbounded` | |
| Weighted squares, times given inequalities | `checkSquares` | `nonnegative`, `lowerBound`, `sharpLowerBound`, `notAllNonnegative` | |
| Squares for `m p` with `0 < m` | the same | `nonnegativeWithMultiplier` | `0 < m` at the point |
| `A = L D Lᵀ` | identity of matrices | `positiveSemidefinite`, `positiveDefinite` | for definite: `0 < D i`, and `L M = 1` |
| Antidifference | the identity of terms | `Recurrences.telescopingSum`, `telescopingLimit` | the identity at the indices summed over |
| Zeilberger's operator | the identity of terms | `Recurrences.creativeTelescoping` | |
| Hypergeometric solution `m(n) t(n)` | `Recurrences.checkHypergeometric` | `hypergeometricSolution`, `substitution` | the denominator of `t(n + 1) / t(n)` has no zero from the start on |
| Initial value problem | both satisfy the recurrence | `Recurrences.closedForm`, `unique` | the leading coefficient isn't zero, or the value is given there |
| Partial fractions | `checkPartialFractions` | `partialFractions` | `q ≠ 0`, and nothing else |
| Greatest common divisor | `checkGcd` | `greatestCommonDivisor`, `gcd_associated` | |
| Coprime, nonzero resultant | `checkCoprime` | `coprime`, `resultant_ne_zero_of_check` | |
| Value of a resultant | one step of division | `resultantStep`, `resultant_vanishes` | the formal degrees |
| `A P = P J`, `P Q = 1` | `Matrices.checkProducts`, `checkInverse` | `similar_pow`, `similar_charpoly`, `exp_similar` | |
| One eigenvalue plus a nilpotent part | `N ^ k = 0` | `exp_block` | |
| `E' = A E`, `E 0 = 1` | derivatives of the entries | `exp_unique` | |
| Pratt, Pocklington | `Primality.checkSteps` | `prime_of_steps` | |
| Pocklington with `F³ ≥ p` | `checkCubeRoot` | `prime_of_checkCubeRoot` | an integer `s` between whose square and the next lies `c₁² - 4 c₂` |
| Divisor, or strong witness | `checkDivisor`, `checkStrongWitness` | `not_prime_of_divisor`, `not_prime_of_strongWitness` | |
| Antiderivative | `checkAntiderivative` | `antiderivative` | the rules and relations at the point |
| Definite integral | | `integralWithExceptions`, `integralWithJumps` | continuity at exceptional points, or one-sided limits; integrability |
| Solution of differential equations | `checkSolution` | `solution` | the rules and relations on an open set |
| No other solution | | `linearSystem_unique`, `linearEquation_unique` | continuous coefficients on the interval, leading coefficient one |
| Sturm's count | `RealRoots.checkCount` | `rootCount`, `isolated`, `allRoots` | no root at an end |
| Sign on an interval | `checkCount` with zero | `positiveOn` | |
| Sign on a half-line | `checkNoSignChange` after a translation | `positiveFrom`, `positiveUpTo` | |
| Unsatisfiable clauses | `Satisfiability.checkUnsatisfiable` | `unsatisfiable`, `entails` | |
| The same by Lean core | `LRAT.check` | `unsatisfiable_of_core` | |

`lean/Verin/Replay/Certificates.lean` has one example of each, and
`lean/Verin/MustFail/Certificates.lean` has certificates that must be refused.

### Derivatives

The derivative of a `Sparse` in functions is a computation once the derivative
of each function is a polynomial in the same functions. `derive` takes these as
a list of rules: for `x`, `e = exp x`, `r = 1 / x`, and `l = log x` they are `1`, `e`,
`-r²`, and `r`. Algebraic facts such as `r x = 1` or `s² + c² = 1` are relations,
and the identity has cofactors for them. The same function is used for
antiderivatives and for differential equations, where the
conclusion is about Mathlib's `iteratedDeriv`.

What the kernel doesn't see is that the rules are right on the set in question.
That is a hypothesis, one `HasDerivAt` lemma per function: here the conditions
appear (`x ≠ 0` for `log x`), and a missing one makes the proof fail.

### Exceptional points

`F' = f` except at countably many points gives the integral if `F` is
continuous there (`integralWithExceptions`). Where `F` jumps, each piece takes
its one-sided limits (`integralWithJumps`). `MustFail` has the step function
that shows why continuity can't be left out.

## What the Rust certificates need

The Rust types are the emitters' own. These are the differences to bridge.

| Rust | To do before it fits |
|---|---|
| polynomial systems: cofactors | clear denominators; one list of exponents per term |
| polynomial systems: `EmptinessCertificate` | the new variable comes first here; one `emptyCase` per choice of inequations |
| optimization: `Optimal`, `Infeasible`, `Unbounded` | multipliers and points over one positive denominator; the multiplier next to its row; bounds on variables as rows |
| real inequalities: `FarkasCertificate` | its `Zero`, `NonNegative`, and `Positive` are about `form = 0`, `≥ 0`, and `> 0`; negate the form for `atMost` and `below` |
| number theory: `PrimalityCertificate` | a tree becomes a list, smaller primes first; exponent and cofactor for each factor; `s` for the cube root |
| number theory: `StrongWitness` | `s` and `d` with `n - 1 = 2ˢ d` |
| summation: recurrences | coefficients, multiplier, and the two sides of the ratio as polynomials with `n` as variable 0 and the parameters after it |
| differential equations | atoms become functions with rules; the residual becomes a `checkSolution` |

A decreasing lexicographic order is best for speed: a graded order is correct,
but `plus` may then leave equal terms apart, and a true identity can fail.

## What rests on what

- Mathlib: Sturm's theorem uses `Verin.Theory.Sturm`, which is proved here
  from Mathlib; the resultant, the order of an element modulo a prime, Picard's
  uniqueness theorem, the fundamental theorem of calculus with a countable
  exceptional set, and the matrix exponential are Mathlib's.
- Lean core: `LRAT.check_sound`.
- Everything else is proved in these files.
- Sources: Pratt 1975; Pocklington 1914; Brillhart, Lehmer, and Selfridge 1975
  (theorem 5); Miller 1976 and Rabin 1980; Cruz-Filipe, Heule, Hunt, Kaufmann,
  and Schneider-Kamp 2017 for LRAT; Petkovšek, Wilf, and Zeilberger, A = B,
  1996; Schrijver, Theory of Linear and Integer Programming, 1986; Basu, Pollack,
  and Roy, Algorithms in Real Algebraic Geometry, 2006.

## What no check computes

Some theorems have hypotheses that no Boolean check covers. An emitter must
prove each of them, or the claim must stay unproved:

- `antiderivative`, `solution`: the derivative rules, and the relations. The
  rules are for all indices: a function without a rule must be constant.
- `integralWithExceptions`, `integralWithJumps`: every one of them, from the
  derivative and the integrability to the one-sided limits.
- `resultantStep`, `resultant_vanishes`: the division and the bounds on the
  degrees. They can hold for formal degrees above the real ones, and then the value
  is the one for these formal degrees, which can be zero for coprime polynomials.
- `telescopingSum`, `creativeTelescoping`, `exp_unique`: the identities and
  derivatives.

Entries left out at the end of a list count as zero, in the check and in the
statement alike, so a short list can't prove more than its statement says. In
`checkSolution` a missing jet would have made an equation weaker without a
sign of it, so there every variable must have a jet.

## Limits

- **Elliptic curves**: a Goldwasser and Kilian certificate needs Hasse's bound,
  which Mathlib doesn't have.
- **Gröbner bases**: that a polynomial is *not* in an ideal is in
  `Verin.Rules.Groebner`, without a check for the kernel yet.
- **RAT steps** are only in core's checker, whose arrays the kernel computes
  slowly. Drop them in the search (no blocked clauses, no symmetry breaking), or
  accept small formulas only.
- **The matrix exponential**: `exp_block` gives the closed form for one
  eigenvalue, and `exp_unique` checks any other form through its derivatives. That
  a matrix is in Jordan form is visible, but isn't a theorem here.
- **Sturm's count needs ends that are no roots.** At a root the emitter moves the end.
- **Jumps**: `integralWithJumps` is for finitely many.
- **Integrability** is always a hypothesis.
- A differential equation with a **singular leading coefficient** has no
  uniqueness here, and none in general (`x y' = y`).
- **Inertia of a Hermite form** (counting real zeros of a system) needs
  Hermite's theorem, which Mathlib doesn't have.

## Open choices

1. **Names.** All are proposals. They live in `Verin.Certificates`, apart
   from the rules, so that a generated proof can tell them from
   `Verin.Rules`. Recommendation: keep the namespace, review the names with the first
   emitter.
2. **Order of the terms.** Lexicographic is the simplest for the kernel.
   Recommendation: sort in the emitter rather than make the order a parameter.
3. **Exponents as lists or as one number.** Packed exponents would make
   products faster, with bounds to prove. Recommendation: lists first,
   and measure on large cofactors.
4. **Which checks come first.** Recommendation: ideal membership, Farkas,
   and Pocklington, whose emitters are closest to the format.
