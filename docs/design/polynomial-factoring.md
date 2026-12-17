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
