# Algebraic numbers

Direction approved 2026-12-17: Cedar gets a first-class exact value for "the
k-th root of an integer polynomial p", certified by an isolating interval
(real roots) or box (non-real roots), like SymPy's `CRootOf` and
Mathematica's `Root`. **Everything below is proposed** (built on the
`algebraic-numbers` branch, 2026-12-17) until the user approves each item;
the list to approve is in [open questions](open-questions.md).

## Representation (proposed)

**The node is `root(#1 ↦ p(#1), k)`**: a call of the function `root` whose
first argument is the anonymous function of the polynomial (the kernel's
`Lambda` with a `Slot` body) and whose second is the index. `p` is
irreducible over ℚ, primitive, with positive leading coefficient, degree at
least 3 (lower degrees fold, below). It prints `root((#1 ↦ -#1 + #1³ - 1), 0)`.

- *Why a call, not a new node kind:* as for matrices, the kernel already has
  everything needed (ordered arguments, interning, facts), and the kernel
  stays frozen.
- *Why a lambda:* the polynomial has no free symbol (`free_symbols` of a root
  is empty), it reads as the polynomial, and it is Mathematica's own form
  (`Root[#^3 - # - 1 &, 1]`). Alternatives: SymPy's `CRootOf(x**3 - x - 1, 0)`
  carries a symbol that is not free (rejected: a bound variable disguised as
  a symbol); a tuple of integer coefficients is fastest to read but
  unreadable when printed (kept as the fallback if reading the body shows up
  in measurements).
- **Equality is node identity.** The canonical form below makes equal
  values one node, so `==` and hashing need nothing extra.
- **The isolating interval is not in the node.** It is derived data,
  recomputed deterministically from the polynomial, and cached per thread
  keyed by the polynomial's value (256 entries, cleared when full; valid
  across workspaces). Putting it in the node would make two nodes for one
  value (different refinements) or freeze one refinement forever.

## Canonical form (proposed, built)

Construction of `root(f, k)`:

1. Rational coefficients are cleared and the content and sign removed.
2. `f` is factored (the existing univariate factorizer). If it is not
   irreducible, the roots of all factors are put in root order with
   multiplicity, and the node is rebuilt from the factor owning root `k`
   with that factor's local index. Roots of distinct irreducible factors are
   distinct numbers, so every comparison needed terminates.
3. **Folding to radicals** (the rule that keeps forms unique):
   - degree 1: the rational;
   - degree 2: `(-b ∓ √D)/(2a)` in canonical radicals (index 0 takes the
     minus sign; for `D < 0` construction gives `√|D|·ⅈ`, so the negative
     imaginary part comes first, matching root order);
   - binomials `a xⁿ + b` (irreducible): `|b/a|^(1/n)·(-1)^t`, which
     construction already makes canonical (`∛2`, `-∛2·(-1)^(1/3)`, ...).
     Without this fold `root(#1 ↦ #1³ - 2, 0)` and `2^(1/3)` would be two
     nodes for one value.
   - Everything else of degree ≥ 3 stays a root value. Cardano and Ferrari
     forms are not produced: they are large, they hide which root is meant
     (casus irreducibilis needs complex radicals for real roots), and they
     would need a canonical form for nested radicals that Cedar does not
     have.
4. Otherwise the lambda is rewritten into its canonical body if needed, and
   the node is kept.

**Known gap:** values that are products of radicals but whose minimal
polynomial is not a binomial (for example `(-1)^(2/7)`, a root of the
seventh cyclotomic polynomial) are not folded, so `root` of a cyclotomic
factor and the power of `-1` are two forms of one value; the same gap
exists already for `(-1)^(1/3)` vs `1/2 + √3·ⅈ/2`. Proposal: detect
`p | xᴺ − r` (all roots of equal modulus, then test `xᴺ mod p` constant for
the bounded `N` of a root of unity in a field of degree `deg p`) and fold to
`r^(1/N)·(-1)^t`; and reduce cyclotomic relations in construction. Open.

## Root order and indexing (proposed, built)

- Real roots ascending, then non-real roots by real part, then by the
  magnitude of the imaginary part, the negative imaginary part first, so
  conjugate pairs are always adjacent. This equals SymPy's and
  Mathematica's "real part, then imaginary part" whenever at most two
  non-real roots share a real part, and keeps pairs adjacent when more do
  (`x⁴ + 4x² + 2`: `-ⅈa, ⅈa, -ⅈb, ⅈb` with `a < b`).
- **Index from 0**, as SymPy and as Cedar's own `entry` and `cofactor`
  (Mathematica counts from 1). Roots count with multiplicity, as in both
  systems, so the indices of a degree-n polynomial are `0..n-1`.

## Isolation and refinement (built, `cedar-polynomials`, `src/roots/`)

- **Real roots:** Descartes' rule of signs with bisection (Vincent, Collins,
  Akritas) on the polynomial scaled into `(0, 1)` (Cauchy bound), exact
  integer transforms only. Output: exact rational roots or open intervals
  with dyadic endpoints where the polynomial has opposite signs (endpoints
  that were roots are split away). Refinement: bisection on exact signs.
- **Non-real roots:** the argument principle on rectangles. Along an edge
  `p = R + iI`; the Cauchy index of `R/I` is `V(0) − V(1)` for the Sturm
  sequence of `(I, R)` when `I ≠ 0` at the corners and `gcd(R, I)` has no
  zero on the edge; four indices sum to twice the number of roots inside.
  Degenerate rectangles (a root or a zero of `I` on the boundary) are moved
  by small dyadic offsets. A quadtree search in the upper half-plane (bottom
  edge lowered until all `(n − r)/2` upper roots are inside) gives isolating
  boxes; conjugates give the lower ones. Refinement bisects the longer side
  with one count per step.
- **Ties in real part:** refinement separates distinct real parts; equal
  ones never separate, so each round tests the simplest rational `c` in the
  overlap and checks that both roots lie on `Re z = c` (a common zero of
  `R(s), I(s)` of `p(c + is)` inside each box). Irrational equal real parts
  are not detected yet: after 128 rounds the search raises
  `PrecisionNotReached` rather than guess. Exact fallback (to do): the real
  parts are roots of `Res_x(p(x), p(2y − x))`; equal real parts are the same
  isolated root of its square-free part.
- **Speed (to do):** refinement is bisection (one bit per exact count);
  Newton steps verified by one count (quadratic convergence) are the next
  step. Today a 64-bit enclosure of a complex root of a cubic costs tens of
  milliseconds in debug builds; the regular-tier tests that need it are in
  the slow tier.

## Enclosures and numeric evaluation (built)

`root` registers the property `constant_enclosure` (name proposed): a hook
called with a precision and the call itself, returning the guaranteed
box in the eight-integer form of `enclosure`. The `"enclosure"` property
cannot serve: it evaluates the arguments to boxes first, and the arguments
of `root` are data (a polynomial), not values. The checker's evaluator
consults `constant_enclosure` before evaluating a call's arguments, so any
expression containing roots is checkable by boxes.

## Facts (built)

Real roots: `Reals` and the sign from the isolating interval; non-real
roots: `Complexes`; always nonzero (an irreducible polynomial of degree ≥ 2
has no zero root) and scalar.

## Comparison and sign (proposed; sign built, comparison partly)

- Sign is a fact (above). Ordering two algebraic numbers is
  `compare_roots` in `cedar-polynomials`: refine both until disjoint.
  Termination: equal values are the same node (canonical form), so two
  distinct root nodes of distinct irreducible polynomials are distinct
  numbers and refinement separates them; roots of one polynomial compare by
  index. Comparisons through `ctx.decide` (conditions such as `r < s`) are
  not wired yet.

## Arithmetic (proposed: unevaluated by default)

Recommended: sums, products, and powers of root values **stay ordinary
expressions** (`root(f, 0) + √2`), like sums of radicals today, and an
explicit operation turns any algebraic expression into one root value:
`minimal_polynomial(expression, variable)` and `to_root(expression)`
(names proposed), by resultants (`Res_y(f(y), g(x − y))` for sums,
`Res_y(f(y), yⁿ g(x/y))` for products, the reversed polynomial for
inverses), factoring, and picking the factor whose isolation contains the
value's enclosure. Reasons: the resultant degree is the product of the
degrees, so automatic folding would make innocent sums cost degree-36
factorizations and print as opaque roots of large polynomials; users of
both SymPy and Mathematica expect `Root[...] + Sqrt[2]` to stay as written
(`RootReduce`/`minimal_polynomial` are explicit there too). Alternative:
fold eagerly within a degree budget (rejected for now: forms then depend
on the budget). Not built.

## Certification (built in part)

- Operations record the certificate kind `root_isolation` (payload
  `[p, roots...]`); the checker `root_counts` (in `cedar-checking`) reads the
  polynomial again from the input, evaluates every result to a guaranteed
  box, and requires Sturm's count (real) or the winding count (complex) of
  the square-free part to find a root in each box, in root order. A box
  without a root raises `ClaimRefuted`. Level: `numerically_checked`.
- To reach `cedar_proved`: certify the identity "root k" exactly: all
  isolating intervals, counts summing to the degree, and the order proofs
  (disjoint real ranges, or the line test for ties) as payload, each count
  recomputed by the checker; plus a check that exact results (rationals,
  radicals) satisfy `p = 0` exactly (radicals need an exact algebraic
  evaluator).
- **Lean (to do):** Mathlib now has `Polynomial.RuleOfSigns`
  (Descartes' bound) and `Polynomial.Sturm.Sequence`; the lemmas to state
  are (1) an interval where `p` changes sign and Descartes' count (or
  Sturm's) is 1 holds exactly one root, (2) the Cauchy-index form of the
  argument principle for rectangles. Not written in this round.

## Operations (proposed names, built)

| Python | Meaning |
|---|---|
| `p.root_of(x, k)` | the root of `p` in `x` at index `k` |
| `p.all_roots(x)` | every root with multiplicity, in root order |
| `p.real_roots(x)` | the real roots with multiplicity, ascending |

They return rationals, canonical radicals, or root values. SymPy's names
are `rootof`/`CRootOf`, `Poly.all_roots`, `Poly.real_roots`.

## Printing and parsing

One-line form `root((#1 ↦ -#1 + #1³ - 1), 0)`; lambdas do not parse yet, so
roots do not round-trip (proposal: parse `root(x ↦ x^3 - x - 1, 0)` once
lambdas parse). LaTeX and a short display such as `root₀(x³ − x − 1)` are
open.

## Eigenvalues (not in this stage)

Out of scope for the bones (user, 2026-12-17). What they would need on top
of this page: `eigenvalues(M)` = roots of the characteristic polynomial's
irreducible factors with multiplicity (rational matrices: Berkowitz,
factor, `all_roots`); symbolic matrices need roots of polynomials with
symbolic coefficients (degree ≤ 2 by formula with guards, higher degree
has no root value); Gaussian-rational matrices need roots over ℚ(ⅈ) (the
norm polynomial, then picking the roots of the original factor);
eigenvectors, diagonalization, and Jordan forms need linear algebra over
ℚ(α) (null spaces with entries in a number field). The SymPy eigen
benchmark items stay blocked.

## Benchmarks

No workload unblocked in this round: the polynomial-root items in
`benchmarks/blocked.json` are whole SymPy test functions
(`test_CRootOf_evalf`, `test_nroots1`, `test_rootof_primitive_element`)
that need numeric evaluation to decimal digits (`evalf`, `nroots`) and
primitive elements, beyond this core.
