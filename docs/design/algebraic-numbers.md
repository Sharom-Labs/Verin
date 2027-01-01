# Algebraic numbers

Direction approved 2026-12-17: Verin gets a first-class exact value for "the
k-th root of an integer polynomial p", certified by an isolating interval
(real roots) or box (non-real roots), like SymPy's `CRootOf` and
Mathematica's `Root`. **Everything below is proposed** (built on the
`algebraic-numbers` branch, 2026-12-17) until each item is finalized;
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
     would need a canonical form for nested radicals that Verin does not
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
- **Index from 0**, as SymPy and as Verin's own `entry` and `cofactor`
  (Mathematica counts from 1). Roots count with multiplicity, as in both
  systems, so the indices of a degree-n polynomial are `0..n-1`.

## Isolation and refinement (built, `verin-polynomials`, `src/roots/`)

- **Real roots:** Descartes' rule of signs with bisection (Vincent, Collins,
  Akritas) on the polynomial scaled into `(0, 1)` (Cauchy bound), exact
  integer transforms only. Output: exact rational roots or open intervals
  with dyadic endpoints where the polynomial has opposite signs (endpoints
  that were roots are split away). Refinement: Newton's method, checked
  by a sign change (below).
- **Non-real roots:** the argument principle on rectangles. Along an edge
  `p = R + iI`; the Cauchy index of `R/I` is `V(0) − V(1)` for the Sturm
  sequence of `(I, R)` when `I ≠ 0` at the corners and `gcd(R, I)` has no
  zero on the edge; four indices sum to twice the number of roots inside.
  Degenerate rectangles (a root or a zero of `I` on the boundary) are moved
  by small dyadic offsets. A quadtree search in the upper half-plane (bottom
  edge lowered until all `(n − r)/2` upper roots are inside) gives isolating
  boxes; conjugates give the lower ones. Each split is a bisection with one
  count (the other half holds the rest). Edge polynomials are computed in
  Gaussian integers (common denominator cleared), not rationals.
- **Ties in real part:** refinement separates distinct real parts; equal
  ones never separate, so each round tests the simplest rational `c` in the
  overlap and checks that both roots lie on `Re z = c` (a common zero of
  `R(s), I(s)` of `p(c + is)` inside each box). After eight rounds the exact
  test decides irrational ties (`roots/ties.rs`): `2 Re α` is a real root
  of the pair-sum polynomial `S(y) = Res_x(p(x), p(y − x))` (whose roots are
  all `α_i + α_j`). With `H₁`, `H₂` the square-free pair-sum polynomials of
  the two roots' polynomials and `G = gcd(H₁, H₂)`, the real parts are equal
  exactly when both doubled real parts are the same root of `G`: each is
  located among its `H`'s isolated real roots by refining the root's box
  until the doubled real range meets one isolating interval, then Sturm
  counts of `G` decide. Unequal real parts then always separate, so
  comparisons no longer give up. Cost: the resultant has degree `n²`
  (`x⁸ + …` with ties at `±√2` takes ~140 ms in debug builds), paid only
  when a tie survives eight rounds. The algebraic-number layer now sorts
  entire conjugate pairs together. Across small factors (degrees at most
  eight) it first tries Newton refinement and the smaller unordered sums
  described below, falling back to the polynomial comparator. The factored
  degree-eight example including recording and replay took 30–40 ms in
  local debug tests; the unfactored polynomial routine is unchanged.
  Alternative: Mathematica-style exact
  arithmetic on real parts (rejected: needs the algebraic-number arithmetic
  this is a part of).
- **Refinement by Newton's method (built):** from the box's center, Newton
  steps run in scaled Gaussian integers (`Z = 2^k z`, `V = 2^(nk) p(z)`,
  `S = 2^((n−1)k) p'(z)`, rounded quotient), precision doubling from 24 bits
  to the target. The result is accepted only after one exact check: a
  candidate box of the target width around the iterate, inside the
  isolating box, with winding count 1 (real roots: a sign change). On
  failure (iterates leave the box, slope zero, no settling), four bisection
  steps and retry. A 66-bit refinement of a complex root of a cubic takes
  ~0.16 ms in debug builds (bisection took tens of milliseconds); the
  slow-tier root tests are back in the regular tier.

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
  `compare_roots` in `verin-polynomials`: refine both until disjoint.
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
(names proposed, built), by quotient elimination, factoring and guaranteed
isolation. The output polynomial is primitive with positive leading
coefficient, e.g. `3x − 2` for `2/3`. `to_root` applies the usual rational,
quadratic and binomial folds after identifying the conjugate. Reasons: the resultant degree is the product of the
degrees, so automatic folding would make innocent sums cost degree-36
factorizations and print as opaque roots of large polynomials; users of
both SymPy and Mathematica expect `Root[...] + Sqrt[2]` to stay as written
(`RootReduce`/`minimal_polynomial` are explicit there too). Alternative:
fold eagerly within a degree budget (rejected for now: forms then depend
on the budget).

For a sum or product the elimination computes the relation of `u + v` or
`uv` in the quotient by the defining equations, rather than expanding
`Res_y(f(y), g(x − y))` or `Res_y(f(y), yⁿ g(x/y))`. Adjoin generators
by monic triangular equations over the rationals; a rational power `a^(m/n)`
satisfies `tⁿ = aᵐ`. Reuse common subexpressions and divide out already
adjoined distinct roots of the same canonical polynomial. For inverses,
strip powers of `X` from a relation for the denominator and solve for its
inverse; the enclosure must also establish definedness. The first linear
dependence of successive powers gives an annihilator. Only one irreducible
factor may remain possible on the input enclosure; similarly only one
isolating box may meet it when choosing a conjugate. Neither step rounds
to a nearest root. The dense quotient has a dimension limit of 1024,
absolute power numerators are limited to 65536, and separation tries up
to 6144 bits. Unsupported inputs or exhausted budgets raise, not guess.

## Certification (built)

- **Operation checker `root_counts`** (in `verin-checking`, independent of
  any certificate): reads the polynomial again from the input, evaluates
  every result to a guaranteed box, and checks the whole claim by exact
  counts (Sturm's for real roots, the winding count for the others). Each
  box must hold one root of the square-free part, and the square-free
  factor with a root there gives its multiplicity. A list must be in root
  order, repeat each root as often as its multiplicity, and have as many
  values as there are roots (the degree, or the number of real roots). For
  an index, the roots before the value are counted. Anything that differs
  raises `ClaimRefuted`. What the boxes leave open makes the claim
  `inconclusive`: a list with equal real parts in different pairs when the
  square-free part has a degree above 5, and the index of a root that is not
  real when another pair has the same real part. Level:
  `numerically_checked`.
- **Certificate `root_isolation`** (format version 1), payload
  `[p, selection, tuple(values...), order, factor...]`: the polynomial as
  `#1 ↦ p(#1)`; which roots (`-1` all, `-2` real, `n ≥ 0` the root at
  index `n`); the values; the distinct roots in root order as
  `(factor, index)` pairs; and per factor `tuple(#1 ↦ q(#1), m, box...)`
  with an isolating box per root of `q` (real: `(lower, upper)`, complex:
  four rationals). `check_certificate` confirms exactly: `Π qᵐ = p`, each
  `q` square-free and the `q` pairwise coprime; one root per box (Sturm,
  an exact rational root, or a winding count of 1 off the real axis);
  consecutive roots in strict root order (separated real ranges,
  mirror-image conjugate boxes or a proved tie), so all `Σ deg q` roots are
  present and distinct; each value is its root (a root node of that factor
  and index, or a value whose guaranteed box lies in the root's box and
  that `q` sends to exactly zero by quotient reduction). Level:
  `verin_proved` only for fully real layouts passing the [extracted
  checker](checker-extraction.md#stage-6-as-built-real-isolation-and-algebraic-values).
  Winding and tie diagnostics alone are inconclusive; the separate
  per-claim Lean replay can certify complex layouts.
  The producer refines consecutive boxes until their real ranges separate
  and gives conjugates mirror-image boxes (their intersection).
- **Equal projections:** on a cross-pair tie, check local indices, signs and
  strict separation of imaginary magnitudes. Compute the polynomial of
  unordered distinct-index sums by Newton sums (degree `n(n−1)/2`). A
  nonreal root and its conjugate give a root at twice its real part.
  Require one distinct real root of the product in the doubled hull by
  Sturm, refining as necessary. No payload change. `conjugatePairSum`
  and `equalRealPartOrder` in `Verin.Rules.AlgebraicNumbers` justify the
  projection and comparison given the sum, count and enclosure facts.
- **`algebraic_value`:** payload `[input, variable or 0, result,
  annihilator, factor, prime, lifted factors…]`, polynomials encoded as
  lambdas except for the public result. Replay reduces the annihilator
  by Horner in the quotient and excludes the complementary factor on a
  guaranteed box after removing all powers of the proposed factor. Check
  primitivity and sign, a square-free degree-preserving prime reduction,
  Frobenius irreducibility of the modular factors and their lifted product.
  A linear factor needs no lifts. Otherwise Hensel uniqueness forces each
  possible divisor to come from a subset; center products scaled by the
  leading coefficient above twice the coefficient bound and test exact
  divisibility through half degree. Subset enumeration can be exponential.
  For `to_root`, also prove the result is a root and count exactly one
  root in a common rectangle. `minimalPolynomialCertificate` and
  `toRootCertificate` prove the mathematical implications in Lean;
  the extracted path instead rechecks direct triangular-ideal membership,
  real bounds and the strict singleton in Lean-proved Rust. The old
  modular search does not by itself prove irreducibility.
- **Lean (built, `lean/Verin/Rules/RootIsolation.lean`):**
  `signChangeRoot` (a sign change gives a root inside, by the intermediate
  value theorem), `descartesAtMostOne` (Mathlib's
  `roots_countP_pos_le_signVariations` from `RuleOfSigns`: at most one
  sign variation, at most one positive root), `isolatedRoot` (sign change
  plus a count bound of one: exactly one root), `sturmCommonRoot` (from
  `Sturm.Sequence`'s `dvd_of_mem_sturmSeq`: a common root of `p` and `q`
  zeroes the whole chain, the degenerate case the search refuses), and
  `sturmChainStart`. Must-fail: `signChangeNotIsolating` (`x³ − x` on
  `(−2, 2)`: a sign change alone does not isolate).
- **Counting rules.** [`sturmDistinctRoots`](../../lean/Verin/Rules/RootIsolation.lean)
  counts distinct roots in `(a,b]` by variation drop. At a multiple root
  use the right limit, not the all-zero list (`sturmRawAtMultiple`). At
  simple endpoints and nonroots `sturmVariations` uses ordinary variations.
  The real box rule handles exact points or count one with root-free ends.
  Positive rescaling of each signed remainder, including the content removal
  in the integer chain, preserves the signs.
- **Rectangles.** [`rectangleRootCount`](../../lean/Verin/Rules/Winding.lean)
  proves that the four signed edge indices sum to twice the interior root
  count with multiplicity. The proof constructs a continuous doubled angle
  from the Sturm variations, cancels the corner terms and computes the turn
  of each linear factor. Recorded certificates cite `realRootIsolationCertificate`
  and/or `complexRootIsolationCertificate` according to all the factor boxes,
  not just the selected roots. They prove the box implications, not the Rust
  implementation, factorization, ordering or value identification.

## Operations (proposed names, built)

| Python | Meaning |
|---|---|
| `p.root_of(x, k)` | the root of `p` in `x` at index `k` |
| `p.all_roots(x)` | every root with multiplicity, in root order |
| `p.real_roots(x)` | the real roots with multiplicity, ascending |
| `e.minimal_polynomial(x)` | primitive irreducible polynomial over the rationals |
| `e.to_root()` | one canonical root of the minimal polynomial |

Root operations return rationals, canonical radicals, or root values. They
also accept a univariate `Polynomial` over `Integers` or `Rationals`, such as
one returned by `characteristic_polynomial(t)` for a matrix in that entry
domain. Pass the undecorated symbol naming the formal variable. Finite-field
coefficients are not lifted to rational numbers for these root queries.
SymPy's names are `rootof`/`CRootOf`, `Poly.all_roots`, `Poly.real_roots`.

## Printing and parsing (built)

One-line form `root((#1 ↦ -#1 + #1³ - 1), 0)`, which now parses back: the
parser reads slots `#1`, `#2`, … and lambdas `(#1 ↦ body)`, `(#1, #2 ↦
body)`, and the printed multi-slot form `((#1, #2) ↦ body)`; slots must
be `#1` to `#n` in order (`(#2 ↦ #2)` is not a lambda). Any polynomial
lambda is accepted and made canonical (`root((#1 ↦ 2·#1³ − 2·#1 − 2), 0)`
is the plastic number). LaTeX: `\operatorname{root}\left(\left(\#1
\mapsto -\#1 + \#1^{3} - 1\right), 0\right)` (the generic call and lambda
forms). Open: a named-variable form (`root(x ↦ x³ − x − 1, 0)`) and a short
display such as `root₀(x³ − x − 1)`.

## Eigenvalues

The exact rational-matrix slice is approved. See [Exact spectra of rational
matrices](rational-matrix-spectra.md): factor the characteristic polynomial
and share exact embeddings and elimination over each number field across
spectral observations. Symbolic matrices need roots of polynomials with
symbolic coefficients (degree ≤ 2 by formula with guards); Gaussian-rational
matrices need roots over ℚ(ⅈ), for example from the norm polynomial followed
by exact filtering. Those slices and the SymPy eigen benchmark items are
outside this implementation.

## Benchmarks

No workload unblocked in this round: the polynomial-root items in
`benchmarks/blocked.json` are whole SymPy test functions
(`test_CRootOf_evalf`, `test_nroots1`, `test_rootof_primitive_element`)
that need numeric evaluation to decimal digits (`evalf`, `nroots`) and
primitive elements, beyond this core.
