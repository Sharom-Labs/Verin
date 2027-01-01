# Univariate factorization and its evidence

`IntegerPolynomial::factor` first uses Yun's decomposition, retaining the
signed content and multiplicities. Each primitive layer has positive leading
coefficient. Remove `x` if present so the remaining constant is nonzero.
Over the rationals, clear denominators, factor the primitive part by Gauss's
lemma and return monic associates with the original leading coefficient.
Both lists use the order of the primitive integer representatives: degree,
then lexicographic coefficients from the constant term up. Zero, like other
constants, has no listed factors.

Large primitive polynomials first get a bounded, exact Eisenstein test.
The test also considers an integer shift and the reciprocal polynomial.
Modulo a candidate prime, use Lucas's theorem to recover and check the
shift from the coefficients; evaluating at the shift modulo the prime
squared checks the required constant valuation without translating `F`.
For a binomial, Capelli's criterion either proves irreducibility or gives
an exact divisor. Roots of unity use cyclotomic factors directly.

For a square-free layer `F`, try primes in ascending order. Keep full-degree
square-free images only. Berlekamp's fixed space gives a deterministic split,
including in characteristic two. Intersect the possible subset degrees of up
to three images; stop early if no proper degree survives. Otherwise choose the
image with fewest factors (first on ties) to limit the search.

For layers with many modular leaves, try bounded van Hoeij-style
recombination before the full subset search. Newton sums of the lifted
leaves, scaled by powers of the leading coefficient, give additive
coordinates for every possible factor. A bound on
root magnitudes bounds the true sums, so rounding scaled sums modulo a
prime power gives a small interval that every actual factor must satisfy.
Floating-point LLL proposes integer row operations on the dual lattice.
Checked integer arithmetic tracks their inverse and bounds each reduced
row's pairing with every factor indicator. The pairing is a multiple of
the scale; if its interval lies strictly between the two nearest nonzero
multiples, it vanishes. Reversing the operations then identifies leaves
that must occur together in every factor. A single group proves
irreducibility; several groups are accepted only if their lifted products
all divide exactly and exhaust the input. Overflow, an inconclusive
partition, or failed reconstruction does not exclude any factors: the
subset search remains a fallback, with leaves that were proved to belong
together multiplied first. Above degree 512, separate limits cap
subset scans and exact reconstruction trials: a subset rejected by the cheap
degree or constant test does not consume a reconstruction trial. Both budgets
reset after an exact split, and exhaustion returns undecided. When the remaining
polynomial is a binomial, try its exact shortcut before scanning any more
subsets. The lattice attempt itself is limited by both the polynomial degree
and the number of modular leaves.

Lift a balanced product tree of monic factors and Bézout inverses by squaring
the modulus at every step. The root represents `F / lc(F)` modulo the final
prime power. For a divisor `G` of the current remainder `R`, the product of
its lifted leaves represents `G / lc(G)`. Scale by `lc(R)` before centering:
`lc(G)` divides `lc(R)`, and Mignotte bounds every coefficient of the scaled
factor by `lc(F) * 2^deg(F) * sum(abs(coefficients(F)))`. A modulus strictly
above twice that bound recovers it uniquely. Reject impossible degrees and
constants not dividing `lc(R) * R(0)` before reconstructing the whole factor.
Take its primitive part and require exact division. Search by subset size, not
degree: a proper divisor would require fewer leaves. Complement symmetry only
halves the search at equal sizes. This fallback remains exponential.

## What is checked

`check(input, run)` multiplies back exactly. It does **not** certify that the
factors are irreducible. The parallel `evidence` entries record linearity,
Eisenstein witnesses, the applicable binomial or cyclotomic criterion,
an irreducible reduction, disjoint proper degree patterns, or
recombination (prime, number of leaves, primes used for degree pruning).

A future certificate could supply the modular factors at each cited prime.
Check primality, full degree, square-freeness and the product; for each monic
factor `h` of degree `d`, check `x^(p^d) = x mod h` and coprimality with
`x^(p^(d/q)) - x` for every prime `q` dividing `d`. Intersecting the certified
subset degrees can then prove irreducibility. This cannot always work: the
Swinnerton–Dyer examples split at every good prime. For those, certify the
lift by reduction and product congruences and replay bounded subset exclusion,
or supply a separately checked lattice argument.

# Multivariate gcd and factorization (2026-12-17)

## Greatest common divisor

`MultivariateIntegerPolynomial::gcd` returns `(g, a/g, b/g)` with `g`'s
leading term positive in the polynomials' own order. Integer contents are
split off, the variables either input uses are reordered by decreasing
degree, and common exponent steps are deflated (`x^k -> x`; a gcd of
polynomials in `x^k` is one in `x^k`). One variable goes to the dense
univariate modular gcd. Several try two algorithms in turn:

1. **Heuristic gcd** (Char, Geddes, Gonnet; points after Liao and
   Fateman): evaluate the last variable at `xi`, recurse, and read `g` back
   from the balanced base-`xi` digits of the images' gcd; the cofactors
   come from exact division (Johnson's quotient heap, which stops at the
   first term the divisor's leading term does not divide). When `g`'s
   digits are too large for `xi`, a cofactor `A` read from its image's
   digits gives `g = a / A`, accepted when it divides `b` (and the same with
   `b`'s cofactor). Proof that an accepted `g` is the gcd, for primitive
   inputs: if `xi >= 2R` with `R = 1 + |a| / |lc a|` (Cauchy's bound for the
   roots of `a`'s leading coefficient in the other variables, as a
   polynomial in the evaluated one), a missing factor `h = gcd / g` would
   have `|h(xi)| <= xi/2` (or `h(xi) = ±1` for the cofactor route), which
   forces `h` into the evaluated variable alone and then to a constant (the
   full argument is in `heuristic/mod.rs`). So `xi = max(2 min(|a|/|lc a|,
   |b|/|lc b|) + 4, ~min(B, 99 sqrt B))` with `B` the smaller height:
   images grow by about two in bits per level rather than three (the
   former `xi = 2 max(|a|, |b|) + 29` tripled them). Six points per level,
   growing like `xi^(5/4)`; past 6,000-bit points it gives up. Sparse and
   moderate-degree inputs (all of SymPy's gcd benchmarks) finish here.
2. **Brown's dense modular gcd**, which always finishes. Modulo 63-bit
   primes (skipping those dividing a leading coefficient) the gcd and both
   cofactors are interpolated together, variable by variable, with
   contents in the evaluation variable removed and images scaled to
   `gamma = gcd(lc a, lc b)`. Unlucky points and primes show a larger
   leading monomial and are skipped; a smaller one restarts. Interpolation
   stops by Brown's degree test (`H * A = gamma a` holds at more points
   than its degree, hence identically), so no modular trial division is
   needed. Primes are combined by the Chinese remainder theorem until the
   images stop changing (or are far below the modulus), then `pp(H)` and
   the cofactors must multiply back exactly; otherwise more primes.

Within Brown's algorithm, an image at a further point is first tried by
Zippel's sparse interpolation with the monomials of an earlier image, with
unknown scales for the leading coefficient (de Kleine, Monagan, and
Wittkopf). It is used only when it divides both images exactly; the dense
image is the fallback.

## Factorization

`MultivariateIntegerPolynomial::factor` returns a signed content and
irreducible primitive factors with positive leading coefficients, ordered
by total degree, number of terms, then terms. Steps:

1. Square-free decomposition (Yun in the first variable present, the
   content in it decomposed recursively; the gcd's cofactors make every
   division exact). One variable present: the univariate factorizer.
2. For each square-free layer: choose a main variable `x` (degree one
   first, then an integer leading coefficient, then the smallest degree),
   split off and factor the content in `x` recursively. Degree one in `x`
   and primitive: irreducible.
3. Otherwise (after Wang): integer points `a` for the other variables,
   zero first, then pseudo-random in a slowly widening range; a point must
   keep `L = lc_x(F)` nonzero and `F(x, a)` square-free of full degree. The
   univariate factorizer splits `F(x, a)`; of three good points the one
   with fewest factors is kept. One factor proves irreducibility.
4. **Leading coefficients** (Wang). When `L` is not an integer it is
   factored, `L = c Π l_j^(k_j)`, and points come from a wider range
   first: a point must also pass Wang's test (each `l_j(a)` has a prime
   factor dividing neither `c` times the image's content nor the earlier
   values; checked before factoring the image). Each image factor `u_i`
   gets `Π l_j^(k)` for the largest `k` with `l_j(a)^k | lc(u_i) cont`,
   scaled by integers so its value at `a` is the start's leading
   coefficient; any remaining image content `δ` multiplies every start and
   lead (target `δ^(r-1) F`). The distribution is used only when every
   `l_j` is placed and the leads multiply to the target's leading
   coefficient. Otherwise, after 24 points without a pass, or when that
   lift fails, every factor gets the whole `L` (target `L^(r-1) F`; start
   `u_i * L(a) / lc(u_i)`). The factors are then lifted by multivariate
   Hensel lifting modulo a 63-bit prime that keeps `F(x, a)` square-free
   and the target's leading coefficient at `a` nonzero (one
   Diophantine equation per power of each variable, solved by [sparse
   interpolation](polynomial-arithmetic.md#sparse-lifting) or else
   densely, base case by partial fractions). With leading coefficients
   imposed the lift is unique, so the lifts modulo several primes combine
   by the Chinese remainder theorem. When the images stop changing (or are
   far below the modulus), the primitive parts in `x` must multiply back
   to `F` exactly; a wrong distribution costs time, never correctness.
5. A lift whose product differs from the target modulo `p`, or a modulus
   past `2 * 2^(Σ deg) * Σ |coefficients|` (twice the Mahler-measure bound
   on any factor's coefficients) without a match, means `F(x, a)` split
   more than `F`: the search continues with further points. By Hilbert's
   irreducibility theorem good points exist; there is no fixed bound on
   the attempts, but every loop checks the `Run`.

`check(input, run)` multiplies back exactly. Evidence per factor:
`Univariate` (the univariate evidence), `Linear` (degree one in a variable,
primitive), or `Evaluation` (main variable, point, and the univariate
evidence of the image: a proper factor of a primitive `G` with
`lc_x(G)(a) ≠ 0` would split `G(x, a)`). Only the univariate evidence's own
claims remain unchecked, as in one variable.

The sparse Diophantine solver and the incremental Hensel error are written
but not compiled yet; see [polynomial
arithmetic](polynomial-arithmetic.md#sparse-lifting). Not yet: early factor
detection.
