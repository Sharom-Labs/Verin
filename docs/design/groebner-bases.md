# Gröbner bases (as built 2026-12-17; names proposed, not approved)

Part of the first stage ("polynomials: rings, factoring, gcd, Gröbner bases",
[scope](scope.md)). Names below are **proposed**; see
[open questions](open-questions.md).

## Operations

| Python | Result |
|---|---|
| `groebner_basis(polynomials, variables, *, order="lexicographic", modulus=None)` | the reduced Gröbner basis, a list |
| `e.reduce(polynomials, variables, *, order="lexicographic", modulus=None)` | the remainder of `e` on division by the list, every term reduced |
| `e.is_in_ideal(polynomials, variables, *, modulus=None)` | whether `e` is in the ideal |
| `is_zero_dimensional(polynomials, variables, *, modulus=None)` | whether the ideal has finitely many common zeros, and at least one |

- **Orders:** `"lexicographic"`, `"graded_lexicographic"`, and
  `"graded_reverse_lexicographic"` (full words; SymPy's `lex`, `grlex`,
  `grevlex`; Mathematica's `Lexicographic`, `DegreeLexicographic`,
  `DegreeReverseLexicographic`). The default is lexicographic, as in SymPy
  and Mathematica. The order of `variables` is the variable order: the first
  is the largest.
- **Variables are required** and every symbol of the polynomials must be
  among them (symbolic coefficients, as in SymPy's `QQ(a)[x]`, are not
  supported yet: `NotPolynomial`). A misspelled order raises
  `InvalidArgument` and lists the three names.
- **Coefficients:** the rationals, or the integers modulo a prime below
  `2^63` with `modulus=p` (a composite or out-of-range modulus is
  `InvalidArgument`). `I` is refused for now.
- **Normalization:** the reduced basis is unique up to scaling its elements.
  Over the rationals each element is printed as a primitive integer
  polynomial with a positive leading coefficient (as Mathematica prints
  them, and SymPy over `ZZ`); modulo `p` elements are monic with residues in
  `-p/2..p/2` (SymPy's symmetric representation). Elements are sorted by
  decreasing leading monomial. The zero ideal gives `[]`, the whole ring
  `[1]`.
- **`is_zero_dimensional` of the whole ring is false** (its dimension is
  -1, as in SymPy and Singular).
- `reduce` is the division algorithm of Cox, Little, and O'Shea (section
  2.3): terms in decreasing order, each divided by the first polynomial whose
  leading monomial divides it. When the polynomials are a Gröbner basis the
  remainder is the unique normal form; otherwise it depends on their order.

Rust: `ctx.groebner_basis(&polynomials, &variables, GroebnerBasisOptions {
order: GroebnerBasisOrder::GradedReverseLexicographic, ..Default::default() })`
(generated; the per-operation enum names are pending approval like the other
generated type names). In `verin-polynomials`:
`MultivariateRationalPolynomial::{groebner_basis,
groebner_basis_with_cofactors, reduce}`, `MultivariateIntegerPolynomial::
{groebner_basis, groebner_basis_modulo, reduce_modulo}`,
`is_zero_dimensional(&[Monomial])`, `GroebnerCofactors`, and
`MonomialOrder::GradedLexicographic` (new).

## Algorithm

**Buchberger's algorithm** with the Gebauer–Möller update (Becker and
Weispfenning, *Gröbner Bases*, algorithm UPDATE: the chain criterion on new
pairs, Buchberger's product criterion, and the removal of old pairs whose
lcm the new leading monomial divides strictly on both sides; basis elements
whose leading monomial a new one divides leave the basis), then
interreduction to the reduced basis. Larger systems use [F4](#f4) as well;
what follows describes Buchberger's algorithm.

- **Pair selection.** Fraction-free computations in a graded order still
  take the lowest total degree first; within a degree they prefer the lowest
  sugar (the degree of the corresponding homogenized computation), then the
  least lcm in the monomial order. This avoids unnecessary coefficient growth
  when two pairs of the same degree have different reduction histories.
  Lexicographic and field computations use the normal strategy (least lcm
  in the monomial order), with sugar as a tie break. Putting sugar first
  regardless of degree was tried and fared poorly on lexicographic
  elimination, repeatedly pairing older high-degree univariate elements.
- **Fraction-free over the rationals.** Inputs are scaled to integer
  polynomials; a reduction step is `p ← s p − t m g` with `s lc(p) = t lc(g)`
  (`s = lc(g)/gcd`, `t = lc(p)/gcd`), and the content is divided out after
  every 32 reduction steps and at the end of each reduction (measured on
  Czichowski: every 2 steps cost 1.6× to 1.9× more instructions than every
  32, since the content's gcds dominate). Results are primitive integer
  polynomials; `MultivariateRationalPolynomial::groebner_basis` divides by
  the leading coefficient. For a multiword coefficient, choose an applicable
  reducer by estimating both cross-products: its leading coefficient scales
  the current row, and the current coefficient scales the reducer. The
  original divisor order breaks ties and is unchanged for field reductions.
- **Modulo a prime** the same code runs over `u64` residues (a field) where F4
  does not answer.
- **Cofactors** (`groebner_basis_with_cofactors`, used while recording) run
  over the rationals and carry, for every element, its expression in the
  inputs through each S-polynomial, reduction, and normalization. They can be
  much larger than the basis; they cost nothing when recording is off.
- **Representation.** A working polynomial is flat: exponent rows `[d, e_1,
  ..., e_n]` (`d` the total degree, so graded lexicographic order is slice
  order and multiplying monomials adds rows) in one vector, coefficients in
  another; a one-word mask of the variables present rejects most divisibility
  tests. One generic implementation over a small coefficient trait (integers
  fraction-free, rationals, residues), monomorphized in the crate; not an
  Aeneas target (results are checked instead).

### F4

F4 (Faugère 1999) reduces all critical pairs of the least degree at once. The
multiples of basis elements that this needs (found by symbolic preprocessing)
are the rows of one sparse matrix, and the new rows of its reduced echelon
form are the new basis elements. In the lexicographic order a step takes the
pairs with the least lcm instead, since one degree has far too many. The
pairs are those that the Gebauer–Möller criteria leave. The reduced basis is
unique, so no result depends on the algorithm.

- **Modulo a prime** F4 does all the work, for every order and every prime
  below `2^64`. Rows are reduced in a dense vector of accumulators below
  `p^2`, so there is one division by `p` per column and not one per product.
  Monomials are packed into 64-bit words with a guard bit per exponent, in
  fields of 8, 16, or 32 bits; the computation starts again with wider fields
  when a guard bit is hit. Beyond 31 bits, and for a single polynomial,
  Buchberger's algorithm answers.
- **Over the rationals** the generators are made homogeneous with a last
  variable `t`. The first prime, just below `2^32`, records its matrices and
  which rows gave something. Further primes, four at a time, repeat only
  those rows. The Chinese remainder theorem and rational reconstruction give
  a candidate, and the candidate is *proved*:
  - For each generator and each S-polynomial `r` that the criteria leave there
    is an equation `D r = Σ x_k u_k + Σ y_j h_j` over the integers, where the
    `u_k` and `h_j` are multiples of candidate elements. It is known modulo
    primes whose product exceeds every coefficient that either side can have,
    so it holds.
  - These are standard representations, so the candidate `H` is a Gröbner
    basis of an ideal that contains the generators. The matrix of the `y_j`
    is invertible, so the `h_j` lie in the ideal of the generators. This last
    inclusion is what Buchberger's criterion alone does not show.
  - In a degree where the leading monomials of `H` leave as few monomials as
    generic forms of the generators' degrees do (Fröberg 1985), the rows that
    gave nothing need no equation.
  - Setting `t = 1` and a last reduction, with equations of the same kind,
    give the reduced basis of the given ideal.

  An unlucky prime can therefore cost time but not correctness: the proof
  rejects the candidate, and another first prime is taken. The full argument
  is in the module `f4/rational/proof.rs`.
- **Both algorithms take turns over the rationals.** F4 needs primes for
  every bit of the basis and of the factors in its proof. With long
  coefficients it can take hundreds of times as long as Buchberger's
  algorithm (measured with an earlier implementation, on three quadrics with
  coefficients of 1,300 bits); with short ones it is often far faster. The
  length is not known in
  advance, and a fixed budget for one algorithm is wrong for some systems. So
  Buchberger's algorithm starts alone with a small head start, and then the
  two alternate, each pausing when it has done as much work as the other,
  until one has the basis. The cost is about twice that of the faster one at
  most, plus the head start. Buchberger's algorithm pauses inside a reduction
  and goes on from there, so nothing is computed twice. Work is counted, not
  timed: the turns are the same on every machine and every run, and the
  result does not depend on them at all.
- **Order of the attempts** over the rationals. The special methods come
  first, as before: modular matrix batches with an exact certificate (graded
  reverse lexicographic order, 6 to 11 variables), elimination for graphs,
  bivariate systems, and order conversion. The turns replace the fraction-free
  computation that came last, and the one that supplies a graded basis for
  order conversion.
- **Interruption.** Every row operation charges its work to one counter,
  which checks the run about every 65,000 units (near 0.1 ms). Limits and
  cancellation reach both algorithms.

### Cofactors from F4

`groebner_basis_with_cofactors` is unchanged: Buchberger's algorithm over the
rationals. F4 computes what cofactors need, and there are three ways to keep
it.

1. **Expand the equations of the proof.** For the rows that gave the `h_j`,
   the equations are a square linear system. Inverting the matrix of the `y_j`
   writes each `h_j` as a rational combination of multiples of generators and
   of elements of lower degree. Substituting degree by degree and setting
   `t = 1` gives the cofactors in the generators. All numbers are exact and
   already bounded. The new work is the inverse of one matrix per degree and
   the expansion, whose result can be much larger than the basis, as it is
   now.
2. **Keep the equations as they are.** A certificate lists the intermediate
   elements with one identity each, over earlier elements, instead of
   expanded cofactors. Its size is near that of the computation. A checker and
   Lean then verify a chain of short identities, and the inclusion
   `⟨G⟩ ⊆ ⟨F⟩` follows by induction. This needs a new certificate payload
   and a small Lean theorem.
3. **Lift the cofactors themselves.** Each modular row carries its expression
   in the generators, and the Chinese remainder theorem reconstructs these as
   well. This needs no inverse, but every prime pays for the long rows, and
   cofactors often have longer coefficients than the basis.

In each case the check is the one that exists: multiply back. Cofactors are
not unique, so recorded payloads would change although the basis does not.

### Open choices

Nothing here is decided.

1. **Cofactors from F4:** which of the three ways above, if any, and whether
   the recorded cofactors may change when the algorithm does.
2. **Modular cofactors:** certificates modulo `p` have none today. F4 could
   give them cheaply; is a certificate for modular bases wanted?
3. **The two matrix methods.** Modular matrix batches (6 to 11 variables,
   graded reverse lexicographic order) certify by exact reduction and the
   Hilbert function, F4 by modular equations with bounds. Keep both, or let
   one take over once they have been measured against each other?
4. **Weights of the work counter.** The head start and the cost of a big
   integer operation relative to a modular one are estimates. They need a
   measurement; they affect speed only.
5. **Threads.** The modular images of different primes are independent, and
   the two algorithms could run on two threads instead of in turns. Both
   change how much processor time a call uses.
6. **The comparison hook.** `groebner_basis_by`, with `GroebnerAlgorithm`,
   runs one algorithm alone for tests and measurements. It is hidden from the
   documentation of the internal crate. Keep it there?

## Certification

Certificate kinds (registered by `verin-checking`, format version 1) and the
checker `buchberger_criterion`:

| Kind | Payload |
|---|---|
| `groebner_basis` | `[tuple(polynomials), tuple(variables), order code (0 lexicographic, 1 graded lexicographic, 2 graded reverse lexicographic), modulus (0: rationals), tuple(basis)]`, then over the rationals `tuple(tuple(cofactors of basis[i])...)` with `basis[i] = Σ_j cofactors[i][j] polynomials[j]` |
| `polynomial_reduction` | `[expression, tuple(polynomials), tuple(variables), order code, modulus, remainder, tuple(quotients)]` |
| `ideal_membership` | `[expression, tuple(polynomials), tuple(variables), order code, tuple(basis), tuple(tuple(cofactors)...), remainder, tuple(quotients)]` |

`is_zero_dimensional` records a `zero_dimensional` certificate with the
same basis payload as `groebner_basis`. Its claim also states the returned
boolean, checked from the basis's leading monomials. `ideal_membership`
likewise binds its returned boolean to the remainder's vanishing.

The checker reads every expression with its own reference arithmetic
(Gaussian-rational terms, its own order comparison written from the
definitions, its own division and S-polynomials; nothing from
`verin-polynomials`) and confirms, for a basis claim:

1. elements nonzero, normalized (positive leading coefficient; monic or a
   primitive integer polynomial), sorted by decreasing leading monomial, and
   reduced (no term of one is divisible by another's leading monomial);
2. every input reduces to zero (`⟨F⟩ ⊆ ⟨G⟩`);
3. every S-polynomial of two elements whose leading monomials share a
   variable reduces to zero (Buchberger's criterion; the product criterion
   covers the rest), so `G` is a Gröbner basis of `⟨G⟩`;
4. with cofactors, `g = Σ c_j f_j` multiplies back (`⟨G⟩ ⊆ ⟨F⟩`).

These are native diagnostics, not a Lean proof of the checker. Even with
cofactors, success is `Inconclusive`; without them the direct checker
can check only 1–3. A failing step can still raise `ClaimRefuted`. `reduce`
repeats division and `polynomial_reduction` checks the supplied quotients.
Neither path grants `VerinProved`. `is_in_ideal` records a normal remainder;
`is_zero_dimensional` records the basis, not the dimension conclusion.
Supported rational certificates can reach `LeanCertified` by separate
per-claim replay. Modular inputs are `Unsupported` by these checkers.
See the [trust inventory](trust-inventory.md).

**Lean.** [`buchberger`](../../lean/Verin/Theory/Buchberger.lean) proves
Buchberger's criterion for every Mathlib `MonomialOrder` over a field.
Choose a representation of a nonzero ideal member with least possible
maximum summand degree. If the leading contributions cancel, rewrite each
against a common pivot using a shifted S-polynomial. This gives a strictly
smaller maximum, a contradiction. [`Reduction`](../../lean/Verin/Theory/Reduction.lean)
connects zero-remainder traces to these representations and proves the
product criterion for pairs skipped by the checker.

Complete rational certificates cite [`groebnerBasisCertificate`](../../lean/Verin/Rules/Groebner.lean)
for the ideal equality, Gröbner property and uniqueness up to scaling;
`idealMembershipCertificate` uses the quotient identity and reduced remainder
to prove the membership equivalence. Sorting and scalar normalization are
separate checks. These are implications of the mathematical checks, not a
verification of the Rust decoder or a Lean replay of an individual payload.

## Workloads

`benchmarks/workloads/sympy-groebner.json`: SymPy's
`sympy/polys/benchmarks/bench_groebnertools.py` (12-vertex graph
three-coloring, 23 and 24 edges) and the benchmark tests of
`sympy/polys/tests/test_groebnertools.py` (minimal polynomial, Katsura 3 and
4, Czichowski, cyclic 4, in the orders SymPy tests). SymPy's own
`benchmarks/` repository has no Gröbner items. Each expected basis was
compared with SymPy's stored answer (`crates/polynomials/tests/polynomials/
groebner/known.rs`). symrs references: its `groebner` from Python, retired
instructions around the call, median of 5 fresh processes (run
`symrs-3cf6e06-groebner-2026-12-17`).

| Workload | Verin instructions | symrs | Verin faster |
|---|---|---|---|
| coloring, 23 edges (lex) | 38.2 M | 567.7 M | 14.9× |
| coloring, 24 edges (lex) | 36.0 M | 570.1 M | 15.8× |
| minimal polynomial (lex) | 3.81 M | 15.8 M | 4.1× |
| Katsura 3 (lex) | 0.333 M | 1.65 M | 5.0× |
| Katsura 3 (grlex) | 0.315 M | 2.22 M | 7.1× |
| Katsura 4 (lex) | 8.12 M | 30.3 M | 3.7× |
| Katsura 4 (grlex) | 1.48 M | 16.9 M | 11.4× |
| Czichowski (lex) | 415 M | 1,513 M | 3.6× |
| Czichowski (grlex) | 3,231 M | 4,421 M | 1.4× |
| cyclic 4 (lex) | 1.20 M | 6.21 M | 5.2× |
| cyclic 4 (grlex) | 1.05 M | 14.6 M | 13.9× |

Czichowski in graded order is the closest: large coefficients, where big
integer products in the fraction-free reduction dominate. These numbers are
from before F4, which has not been measured yet.
