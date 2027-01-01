# Gröbner bases (as built 2026-12-17; names proposed, not approved)

Part of the first stage ("polynomials: rings, factoring, gcd, Gröbner bases",
[scope](scope.md)). Names below are **proposed**; see
[open questions](open-questions.md).

**State:** F4, the turns between the two algorithms, cofactors from F4, and the
sparse change of order are in use. Number fields and parameters work and are
tested, but nothing calls them yet, and their names are hidden from the
documentation of the crate.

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
- **Modulo a prime** the same code runs over `u64` residues (a field), first up
  to a limit of work, and then in turns with F4.
- **Cofactors** (`groebner_basis_with_cofactors`, used while recording) run
  over the rationals and carry, for every element, its expression in the
  inputs through each S-polynomial, reduction, and normalization; for larger
  systems [F4](#cofactors-from-f4) takes its turns. They can be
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

- **Modulo a prime** F4 takes every order and every prime below `2^64`. Rows are
  reduced in a dense vector of accumulators below `p^2`, so there is one
  division by `p` per column and not one per product. Monomials are packed into
  64-bit words with a guard bit per exponent, in fields of 8, 16, or 32 bits;
  the computation starts again with wider fields when a guard bit is hit.
  Beyond 31 bits Buchberger's algorithm answers.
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
- **Both algorithms take turns.** F4 needs primes for every bit of the basis
  and of the factors in its proof. With long coefficients it can take hundreds
  of times as long as Buchberger's algorithm (three quadrics with coefficients
  of 1,300 bits); with short ones it is often far faster. The length of the
  results is not known in advance. So Buchberger's algorithm starts alone with
  a head start, after which F4 works, and now and then the other one goes on
  for a share of its work. The first of the two to finish gives the basis.

  | Coefficients | Head start, in units of work | About |
  |---|---|---|
  | rationals, up to 16 bits | `2^22` | 80 M instructions |
  | rationals, longer | `4 · 10^8`, and more with the cube of the length up to 400 bits | 8,000 M |
  | rationals with cofactors | `2^21` | 80 M |
  | modulo a prime | `2^18` | 3 M |

  The share is a quarter of F4's units, which is about half of its time: a unit
  of Buchberger's algorithm over the rationals takes 15 to 30 instructions, and
  one of F4 12 to 18. The price of a step grows with the length of its
  coefficients and, when it carries them, with the cofactors. The algorithm
  pauses inside a reduction and goes on from there, so nothing is computed
  twice. Work is counted, not timed: the turns are the same on every machine
  and every run, and the result does not depend on them at all.
- **What the turns cost.** A system that Buchberger's algorithm solves within
  the head start costs what it did before. Beyond it the result costs up to
  about three times what the better algorithm would have cost alone; see
  [the measurements](#before-f4-and-with-it).
- **Order of the attempts** over the rationals. Three special methods come
  first: elimination for graphs, bivariate systems, and order conversion. The
  graded basis that order conversion starts from comes from the turns, too.
  The modular matrix batches with an exact certificate, which did graded
  reverse lexicographic orders with 6 to 11 variables before, are gone. F4 alone
  was faster on nearly all systems measured, by up to 19 times; the exceptions
  are small ones, and one with coefficients of 30 bits, which Buchberger's
  algorithm finishes within its head start.
- **Interruption.** Every row operation charges its work to one counter,
  which checks the run about every 65,000 units (near 0.1 ms). Limits and
  cancellation reach both algorithms.

### Number fields

`MultivariateRationalPolynomial::groebner_basis_over_number_field(polynomials,
defining, run)` takes the generator `z` of `Q[z]/(m)` as the last variable. `m`
has to be irreducible, which is checked by factoring it. Nothing says which
root of `m` is meant: the basis holds for each of them.

- `x^2 - z y` and `x y - 1` with `z^2 = 2` have the lexicographic basis
  `x - z y^2`, `y^3 - z/2`.
- Small systems are solved by Buchberger's algorithm with exact arithmetic.
  After a fixed amount of work F4 takes turns with it, in the ring
  `GF(p)[z]/(m)`. That
  need not be a field: only the pivots have to be invertible, and otherwise
  the next prime is taken. The steps are repeated for further primes, and each
  coefficient is lifted as `deg m` rational numbers.
- F4 takes fields of degree up to 16. Beyond that Buchberger's algorithm goes
  on alone.

### Parameters

`MultivariateIntegerPolynomial::groebner_basis_with_parameters(polynomials,
count, run)` takes the last `count` variables as parameters and works over the
field of rational functions in them. The result is a `ParametricGroebnerBasis`:
the basis without fractions, and its leading coefficients.

- `x^2 - a` and `x y - b` have the basis `b x - a y`, `a y^2 - b^2`, with the
  leading coefficients `b` and `a`.
- **Special values.** Where no leading coefficient is 0, the basis is still a
  Gröbner basis, with the same leading monomials, of an ideal that *contains*
  the given polynomials. The ideals need not be equal: `a x - a` has the basis
  `x - 1` with the leading coefficient 1, and for `a = 0` the given ideal is 0.
  `holds_at(polynomials, values)` decides equality at one point, by two bases
  over the rationals. No claim "these are all solutions" may be made from the
  leading coefficients alone.
- **All values.** `groebner_basis_cases(polynomials, count, run)` gives a finite
  list of cases, each with equations, polynomials that are not 0, and a minimal
  Gröbner basis. Exactly one case applies at each point, and there its basis
  generates the same ideal as the input (Kapur, Sun, and Wang 2010, theorem
  4.3). The system above has four:

  | Equations | Not 0 | Basis |
  |---|---|---|
  | | `b`, `a` | `b x - a y`, `a y^2 - b^2` |
  | `b` | `a` | `x^2 - a`, `a y` |
  | `a`, `b` | | `x^2`, `x y` |
  | `a` | `b`, `b^2` | `1` |

  Only the lexicographic order is offered. Each case costs one basis in all
  variables, and there can be very many cases. The list is not minimal, and
  conditions are not factored (`b^2` above).
- F4 works at points modulo primes. The parameters run over the curve `a_i =
  c_i + z^(E^(i-1))`, so the coefficients become functions of `z`. They are
  found by interpolation and the Euclidean algorithm (Monagan, "Maximal quotient
  rational reconstruction", 2004), and the powers of `z` are read in base `E`.
  Another point shows whether `E` is large enough.
- F4 gives up beyond 2,048 points for one prime, which three parameters with
  high degrees reach soon. Buchberger's algorithm goes on then.

### Why bad primes and points do no harm

Both use one exact proof (`certify.rs`). Let `R` be a local domain with the
field of fractions `K` and the residue field `k`, `F` homogeneous polynomials
over `R`, and `G` homogeneous polynomials over `K`. If `F` reduces to zero by
`G`, if `G` passes Buchberger's criterion, and if the leading monomials of `G`
are those of a Gröbner basis of `F` over `k`, then `G` is a Gröbner basis of
`(F)` over `K`. The first condition gives `(F) ⊆ (G)`. The rank of the
multiples of `F` of one degree can only fall in `k`, so the last two give
equal dimensions. This is Arnold's argument (2003, theorem 7.1) for other rings:
`Z_(p)[z]/(m)` and `Z[a]`, localized. It uses that the computation in `k` has
the right leading monomials; the candidate itself is checked exactly.

The comparison of homogeneous monomials needs the lexicographic or the graded
reverse lexicographic order. For the graded lexicographic one a basis in the
graded reverse one is converted by Buchberger's algorithm.

### Cofactors from F4

Small systems carry cofactors through Buchberger's algorithm over the
rationals. After a fixed amount of work F4 takes turns with it. It computes and
proves the basis, and a
second replay of its steps finds the cofactors modulo primes: the rows of a
step are a linear system for its new polynomials, and the expressions of the
rows are known. They are lifted like the basis. Then `Σ c_k f_k` is multiplied
out over the rationals and compared with the element, so the identity does
not rest on the lift. If the cofactors have more than about 8 million terms,
Buchberger's algorithm goes on.

This is what makes recording of larger systems possible: the cofactors of
Buchberger's algorithm have coefficients that are far longer than necessary, and
it multiplies them as fractions.

The other two ways were to expand the exact equations of the proof, which
needs an inverse matrix of integers for each degree, and to keep a chain of
short identities as a new certificate. The second one would give much smaller
certificates, and remains a choice below.

### Change of order in shape position

Modulo a prime the lexicographic basis follows from the values of one linear
form on the powers of the last variable (Faugère and Mou 2017): `2 D` products
of a vector with the sparse matrix of the multiplication, a recurrence by
Massey's algorithm, and one division of polynomials per variable, for the
dimension `D`. That replaces the elimination in a dense `D × D` matrix, which
took `D^3` operations. If the recurrence has the degree `D`, the result is
right modulo the prime without luck. The exact check over the rationals is
the one from before.

### The Hilbert function

With `GroebnerAlgorithm::Hilbert` (Traverso 1996) F4 first proves a basis for the
graded reverse lexicographic order. Its Hilbert function says in each degree
how many leading monomials are missing in the order that is wanted. Steps stop
when there are enough, and no row that would give nothing needs a proof. It is
reached through the hidden `groebner_basis_by` only: it was 2.2 times faster on
cyclic 6 in the graded lexicographic order and 4.7 times faster on eco 6 in the
lexicographic one, but 20 to 100 percent slower on most other systems.

Buchberger's algorithm with signatures (Faugère 2002, Gao, Volny, and Wang 2016)
was written and measured, and left out: it was slower than Buchberger's
algorithm on nearly every system, often by far. Few reductions give zero, but
each of the others costs more.

### Proposed in Python

Nothing of this is approved or bound.

```python
groebner_basis([x**2 - sqrt(2)*y, x*y - 1], [x, y])
# [x - sqrt(2)*y**2, y**3 - sqrt(2)/2]

groebner_basis([x**2 - a, x*y - b], [x, y], parameters=[a, b])
# [b*x - a*y, a*y**2 - b**2], conditions: a != 0, b != 0
```

The first needs a common field for all algebraic numbers of the input. The
second has to state the leading coefficients as conditions, and that other
special values can have more solutions. Without `parameters`, symbols that are
no variables stay an error.

### Open choices

Nothing here is decided.

1. **Recorded cofactors.** Cofactors of large systems now come from F4, so
   recorded payloads change although the basis does not. Recommended: accept
   it, since the checker multiplies back. A chain of short identities would
   be a smaller certificate, with a new payload.
2. **Modular cofactors:** certificates modulo `p` have none today. F4 could
   give them cheaply; is a certificate for modular bases wanted?
3. **Threads.** The modular images of different primes are independent, and
   the two algorithms could run on two threads instead of in turns. Both
   change how much processor time a call uses.
4. **The comparison hook.** `groebner_basis_by`, with `GroebnerAlgorithm`,
   runs one algorithm alone for tests and measurements. It is hidden from the
   documentation of the internal crate. Keep it there?
5. **Special values of parameters.** Return one generic basis with its
   conditions, or the cases for all values? Recommended: the generic basis,
   with `holds_at` turned into a stated condition, and the cases on request.
6. **The Hilbert function by default** for lexicographic bases of ideals with
   infinitely many zeros, where the change of order does not apply.
   Not recommended so far, see [above](#the-hilbert-function).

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
older than F4, which leaves all of these systems to Buchberger's algorithm.

### Before F4 and with it

Instructions of one call in millions, before F4 and with it, with the two
algorithms in turns (2027-01-01). Quadrics and quartics are random and dense,
with coefficients of 4 bits if nothing else is said. `>` marks a computation that
was stopped.

**Over the rationals:**

| System | Order | Before | With F4 | Faster |
|---|---|---|---|---|
| Katsura 5 | grlex | 178 | 120 | 1.5× |
| Katsura 5 | grevlex | 67.6 | 70.6 | 1.0× |
| Katsura 7 | grlex | 27,706 | 1,663 | 17× |
| Katsura 7 | grevlex | 5,230 | 488 | 11× |
| Katsura 7 | lex | 22,479 | 17,775 | 1.3× |
| Katsura 8 | grevlex | 47,671 | 3,160 | 15× |
| cyclic 6 | grlex | 3,323 | 1,593 | 2.1× |
| cyclic 6 | grevlex | 228 | 186 | 1.2× |
| eco 9 | grlex | 10,938 | 1,476 | 7.4× |
| eco 9 | grevlex | 2,843 | 1,384 | 2.1× |
| Noonburg 4 | lex | >64,336 | 3,456 | >19× |
| Noonburg 6 | grevlex | 666 | 334 | 2.0× |
| 6 quadrics in 6 variables | grevlex | 29,617 | 2,671 | 11× |
| 9 quadrics in 6 variables, 10 bits | grlex | >87,468 | 1,416 | >62× |
| graph coloring, 23 edges | lex | 61.3 | 61.5 | 1.0× |
| 9 quadrics in 6 variables, 10 bits | grevlex | 924 | 1,095 | 0.8× |
| eco 7 | grevlex | 48.4 | 81.7 | 0.6× |
| 3 quadrics in 4 variables | grlex | 93.6 | 268 | 0.3× |

The last three are the kind that lose: both algorithms take about as long, or
Buchberger's algorithm would have been done soon after its head start.

**Modulo 32,003:**

| System | Order | Before | With F4 | Faster |
|---|---|---|---|---|
| Katsura 5 | grevlex | 32.7 | 7.8 | 4.2× |
| Katsura 7 | grevlex | 2,420 | 132 | 18× |
| Katsura 8 | grevlex | 21,711 | 838 | 26× |
| cyclic 5 | lex | 2,984 | 125 | 24× |
| cyclic 6 | grlex | 980 | 45.1 | 22× |
| eco 8 | grevlex | 495 | 47.0 | 11× |
| 6 quadrics in 4 variables | lex | 2,404 | 15.0 | 160× |
| graph coloring, 23 edges | lex | 26.9 | 24.9 | 1.1× |
| Katsura 4 | lex | 629 | 846 | 0.7× |
| 2 quartics in 2 variables | lex | 2.4 | 4.2 | 0.6× |

**With cofactors, over the rationals:**

| System | Order | Before | With F4 | Faster |
|---|---|---|---|---|
| graph coloring, 23 edges | lex | 307,271 | 684 | 450× |
| minimal polynomial | lex | 1,396 | 82.7 | 17× |
| Katsura 4 | lex | 3,326 | 137 | 24× |
| Katsura 5 | grevlex | 1,846 | 254 | 7.3× |
| Czichowski | grlex | >399,992 | 293 | >1,366× |
| cyclic 5 | grevlex | 522 | 203 | 2.6× |
| eco 7 | grevlex | 5,348 | 706 | 7.6× |
| 4 quadrics in 4 variables | grevlex | 1,335 | 419 | 3.2× |
| Noonburg 4 | grevlex | 36.3 | 36.2 | 1.0× |
| 3 quadrics in 3 variables, 30 bits | grlex | 232 | 289 | 0.8× |

Small systems like a circle and a line, below 0.3 M instructions, mostly cost
1,000 to 7,000 instructions more than before, typically 2 to 6 percent.
