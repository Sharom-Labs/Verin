# Univariate factorization and its evidence

`IntegerPolynomial::factor` first uses Yun's decomposition, retaining the
signed content and multiplicities. Each primitive layer has positive leading
coefficient. Remove `x` if present so the remaining constant is nonzero.
Over the rationals, clear denominators, factor the primitive part by Gauss's
lemma and return monic associates with the original leading coefficient.
Both lists use the order of the primitive integer representatives: degree,
then lexicographic coefficients from the constant term up. Zero, like other
constants, has no listed factors.

For a square-free layer `F`, try primes in ascending order. Keep full-degree
square-free images only. Berlekamp's fixed space gives a deterministic split,
including in characteristic two. Intersect the possible subset degrees of up
to three images; stop early if no proper degree survives. Otherwise choose the
image with fewest factors (first on ties) to limit the search.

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
halves the search at equal sizes. The worst case is exponential; van Hoeij's
LLL-based recombination is a future step.

## What is checked

`check(input, run)` multiplies back exactly. It does **not** certify that the
factors are irreducible. The parallel `evidence` entries record linearity,
an irreducible reduction, disjoint proper degree patterns, or exhaustive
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

1. **Heuristic gcd** (Char, Geddes, Gonnet): evaluate the last variable at
   `xi = 2 max(|a|, |b|) + 29`, recurse, and read `g` and both cofactors
   back from balanced base-`xi` digits. Accepted only when `g * A = a` and
   `g * B = b` exactly (with primitive inputs that also makes `g`
   primitive, so by their theorem it is the gcd). Six growing points per
   level; past 6,000-bit points it gives up. Sparse and moderate-degree
   inputs (all of SymPy's gcd benchmarks) finish here.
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

Zippel's sparse interpolation was not chosen: it needs a probabilistic
form assumption plus the leading-coefficient normalization problem
(Wang's or de Kleine–Monagan–Wittkopf's fix), and the heuristic gcd already
covers the sparse benchmark inputs. Brown is the robust fallback; a sparse
algorithm is the next step for dense-in-many-variables inputs that defeat
the heuristic (exponential in the number of variables).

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
4. Every factor is given leading coefficient `L` (target `L^(r-1) F`;
   start `u_i * L(a) / lc(u_i)`), and the factors are lifted by
   multivariate Hensel lifting modulo a 63-bit prime that keeps `F(x, a)`
   square-free (coordinates shifted so `a` is zero; one Diophantine
   equation per power of each variable, base case by partial fractions).
   With leading coefficients imposed the lift is unique, so the lifts
   modulo several primes combine by the Chinese remainder theorem. When the
   images stop changing (or are far below the modulus), the primitive
   parts in `x` must multiply back to `F` exactly.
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

Not yet: Wang's leading-coefficient distribution (factor `L` and assign its
factors by distinct prime divisors of their values), which would avoid the
`L^(r-1)` growth on inputs with polynomial leading coefficients; early
factor detection; a sparse (Zippel-style) Diophantine solver.
