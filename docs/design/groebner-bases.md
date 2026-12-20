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
interreduction to the reduced basis. F4 was not done in this pass: it needs a
symbolic preprocessing step and a sparse linear algebra kernel over ℚ and
ℤ/p, which is several times the code; Buchberger already beats symrs on every
SymPy workload. F4 (or F5-style signatures) is the next step for larger
systems.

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
- **Modulo a prime** the same code runs over `u64` residues (a field).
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
- **Multi-modular acceleration was not done.** Reconstructing a basis from
  bases modulo several primes needs a proof that the result generates the
  same ideal: checking Buchberger's criterion and that the inputs reduce to
  zero shows `⟨F⟩ ⊆ ⟨G⟩` and that `G` is a Gröbner basis, but `⟨G⟩ ⊆ ⟨F⟩`
  needs cofactors or a theorem only known for homogeneous ideals (Arnold
  2003; Idrees, Pfister, and Steidel 2011 verify with a final test that is
  itself probabilistic for non-homogeneous input). Open question below.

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
integer products in the fraction-free reduction dominate. Multi-modular
reconstruction (once its verification question is settled) or F4 would be
the way past it.
