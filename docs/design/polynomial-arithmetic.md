# Long and sparse polynomial arithmetic

**Status: built and tested.** Every method was compared with the one it
replaces on thousands of random inputs, and every threshold comes from
instruction counts of the release build. No Python name, signature, or result
form changes.

`IntegerPolynomial::multiply` and `divide_exact` and
`ModularPolynomial::multiply` are extracted to Lean, with proofs about the
products there (the integer one below 16 coefficients), and the checker core
calls the last. They are unchanged. The transforms and the
modular exact division have separate entries, `multiply_fast` and
`divide_exact_fast` (hidden from the documentation), which only searches call:
gcds, divisions, lifting, and recombination. The two new modules are on the
extraction's list of exclusions, beside the gcd.

## What changes

| Operation | Before | Now |
|---|---|---|
| Integer polynomials, product within gcds and factoring | Kronecker substitution, with the portable Karatsuba product below it | From 28 coefficients, transforms modulo several 62-bit primes when a cost formula favors them over Kronecker substitution |
| Polynomials modulo `m`, product within gcds and factoring | Schoolbook, or small-prime transforms in the half-GCD | Transforms from about 30 coefficients in a transform's own field and 64 to 128 elsewhere |
| Integer polynomials, exact division within gcds and factoring | Schoolbook | From 24 coefficients in the divisor and in the quotient (more for coefficients above 300 bits), images modulo primes and a proof |
| Modular remainders and gcds of moderate length | A two-word remainder per entry | One-word row steps (Shoup) from degree 4, for moduli below `2^63` |
| Polynomials modulo `m`, division | Quadratic, except within gcds | Newton's iteration from degree 150 to 1,000, by modulus |
| Modular Bézout cofactors | Euclid, quadratic | Half-GCD from 128 to 800 coefficients, by modulus |
| Remainders by monic divisors in Hensel lifting | Quadratic | A reciprocal from Newton's iteration, from degree 64 to 270, by modulus; portable products only to 900 bits |
| Recombination by lattices | Monic inputs; a partial answer was discarded | Any leading coefficient; joined factors shorten the subset search |
| Lifting of multivariate factors | Coordinates shifted to the point, dense Diophantine equations, full products at every step | Variables stay unshifted; corrections are interpolated from the monomials of the last one |
| Sparse gcd images | Gaussian elimination | Quadratic solution of the Vandermonde systems |
| Resultants with two or more parameters | Subresultant sequence | Evaluation and interpolation for dense inputs |

Measured against the methods before, in instructions on one Apple core,
without GMP:

| Input | Faster |
|---|---|
| Integer product, 64, 256, 1,024 coefficients | 2.2×, 5×, 10× |
| Integer exact division, 256 coefficients of 8 and of 62 bits | 4.5×, 14× |
| Integer gcd with a planted factor, 40-bit coefficients, degree 80 and 300 | 9×, 24× |
| Modular gcd, 62-bit prime, degree 20, 100, 1,000 | 3×, 5×, 8× |
| Two factors of degree 80 with 64-bit coefficients | 1.4× |
| Product of two sparse polynomials in 3, 4, 5 variables, factored | 1.1× to 60× |
| Resultant of two dense quintics with two parameters | 10× to 110× |

Van Hoeij's recombination, Brown's and Zippel's gcds, the heuristic gcd,
heap and dense sparse products, and the half-GCD for plain gcds were already
there and stay.

## Examples

All of these use operations that exist:

- Inside a gcd or a factorization, the product of two integer polynomials
  with 10,000 coefficients of one word needs three primes and transforms of
  length `3 * 2^13`.
- `(x^20 + y^20 + z^20 + w^20 + 1)` times a similar sparse polynomial,
  expanded and then factored: the lift solves each correction from as many
  univariate equations as the last correction's widest power of `x` has
  terms, plus one, instead of one for each monomial of the degree box.
- The product of three minimal polynomials of sums of square roots, one of
  them reversed so that its leading coefficient is 46,225: 40 factors at
  each good prime, recombined by the lattice.

## Products by transforms

The 32 primes have the form `c 2^32 + 1` and lie just below `2^62`. A table
gives each prime with an element of order `2^32`; a constant assertion checks
`root^(2^31) = -1` at compile time. The transforms are Pollard's (1971), with
the lazy butterflies of Harvey (2014), Shoup's multiplication by a fixed
factor, and Montgomery's reduction for the pointwise products. Forward
transforms leave their output in bit-reversed order, so nothing is permuted.
A product whose length is at most three quarters of a power of two is taken
modulo `(x^n - 1)(x^(n/2) - i)` instead, one step of van der Hoeven's
truncated transform (2004).

*Why the product is exact.* A coefficient of the product is a sum of at most
`min(n, m)` products, so its bits are bounded before anything is computed.
The number of primes is the least whose product exceeds twice that bound. The
centered residue is then the coefficient. Nothing is probable here.

The working memory is charged to the engine's account, and a product that
would take more than a quarter of what is left, or is longer than `2^24`,
goes to Kronecker substitution.

With GMP, Kronecker substitution is faster for wide coefficients (from about
128 bits in short products), and the cost formula then uses GMP's cost. Coefficients
of up to 62 bits gain there, too, by up to 2.4 times.

## Exact division

A nonzero remainder modulo a prime that keeps the divisor's leading
coefficient proves that the division is not exact, and so does a content that
doesn't divide (Gauss's lemma). Otherwise the quotient's images are combined
until they stop changing. Then `a - q b` vanishes modulo the product `M` of
the primes. If the sizes of `a`, `b`, and `q` bound its coefficients below
`M`, it is zero. If they don't yet, `q b` is multiplied back. The gcd over
the integers uses the same divisions for its proof and now returns their
quotients as the cofactors.

## Recombination with any leading coefficient

For a polynomial with leading coefficient `a`, the numbers `a r` over its
roots `r` are algebraic integers: they are the roots of the monic polynomial
with coefficients `a^(i-1) a_(n-i)`. So the power sums of `a r` over the roots
of any factor in `Z[x]` are integers, and the root bound of that monic
polynomial bounds them. Multiplying each lifted factor's k-th trace by `a^k`
is all that changes in the lattice (van Hoeij 2002).

The powers of `a` make the lattice's lift longer by about 40 times the bits
of `a`. Inputs with a leading coefficient other than one therefore go
to the subset search first, which usually finds all factors with small
subsets, and the lattice follows when more than `2^20` subsets of one size
remain. Trying the lattice first was up to 25 times slower on products of 40
to 80 small factors.

If the lattice joins some modular factors but the products don't divide, the
joined groups are still proved: no factor separates a group. The subset search
then starts from the groups. The recorded number of modular factors in the
evidence still counts single ones.

## Sparse lifting

This follows Monagan and Tuncer (2016, 2018), with leading coefficients
distributed by Wang's method (1978) as before.

To restore a variable `y` at `α`, the target and the factors are expanded in
powers of `y - α`; the variables restored earlier are not shifted, so sparse
factors stay sparse. Each power needs corrections `σ_i` with
`Σ σ_i Π_(j≠i) a_j = c`. Their monomials are guessed to be those of the last
nonzero corrections, at first those of the factors. At the powers
`β, β², ...` of one point, every equation is univariate. The coefficients
follow from the values by solving transposed Vandermonde systems (Zippel
1990), with one value more than there are unknowns. If the recent monomials
fail, all monomials seen so far are tried, then the dense method.

*What is checked.* Each set of corrections is multiplied out in its equation
modulo the prime before it is used. At the end of a stage the product equals
the target in every power of `y`, including the vanishing ones. The product of
the factors over the integers is then compared with the input, as before. A
wrong guess costs time only.

## Resultants with several parameters

Modulo a prime below `2^31`, the last parameter takes as many values as the
degree bound requires, and the images have one parameter less (Collins 1971).

- *Degree.* The Sylvester determinant has `n` rows of one input and `m` of the
  other, so its degree in a parameter is at most `n d_a + m d_b`.
- *Substitution.* The determinant commutes with a substitution that keeps both
  leading coefficients. Together these vanish at no more than `d_a + d_b`
  values, so enough values remain.
- *Size.* Hadamard's inequality on the product of unit circles bounds every
  coefficient. Primes are added until their product exceeds twice the bound.

The choice needs at most `2^18` coefficients within the degree bounds and
inputs dense enough that the result fills them: three terms in a coefficient
on average, or two with a small bound, when both degrees are at least three;
five when one degree is two and the other at least six.
Otherwise the subresultant sequence runs as before. `subresultants` itself is
unchanged: its result contains every member of the sequence.

## Certificates and proofs

The results need no new certificate. A product, quotient, gcd, or
factorization is checked by multiplying back, which the checkers already do
with the schoolbook methods. A resultant is checked against the Sylvester
determinant at sample points, which is not a proof; its proof rests on the
bounds above.

Mathlib theorems that would carry the proofs (names to be confirmed
against the pinned version):

- Transforms: `IsPrimitiveRoot` and its geometric sums; the discrete Fourier
  transform over `ZMod n` needs a version over a general ring.
- Reconstruction: `Nat.chineseRemainder` and uniqueness of the centered
  residue (`Int.ModEq` with a size bound).
- Exact division: `Polynomial.content_mul` and
  `Polynomial.modByMonic_eq_zero_iff_dvd`.
- Traces: the root bound for a monic polynomial, and `IsIntegral` of sums and
  powers. Newton's identities are `MvPolynomial.psum`'s.
- Resultants: `Polynomial.resultant` and `RingHom.map_det`. Hadamard's
  inequality may have to be proved.

## Checked by script

- The 32 primes (Miller–Rabin) and their roots.
- The cyclic transforms of every length to 64 and 299 products modulo
  `(x^n - 1)(x^(n/2) - i)` against direct convolutions.
- The Vandermonde solver with redundant values.
- The sparse lift of 40 random products with two to four variables: 39 were
  recovered with no dense equation; one point gave images that aren't coprime
  and was skipped.
- Remainders by Newton's reciprocal for 400 random divisions, with prime
  powers and composite moduli.
- The bound on the lattice's traces for the product with leading coefficient
  46,225: the three true factors satisfy it, and none of 300 random subsets do.
- The expected resultant in the tests against Sylvester determinants.
- The evaluation and interpolation of resultants for ten random pairs with two
  or three parameters, whose leading coefficients vanish at many nodes, against
  Sylvester determinants at random points modulo the prime.

## Limits

- Translating a variable in the modular image stops, undecided, when it would
  write more than `2^24` terms. Its memory is linear in the degree.
- A trial division by a guessed gcd that grows past the quotient's limit
  counts as unconfirmed, and the next method goes on. A quotient term beyond
  the difference of the degrees in any variable ends the trial at once.
- Products modulo a prime whose exponents would pass 32 bits are refused.
- No parallel work inside one transform; only the primes are spread over the
  threads.
- Products with coefficients of more than about 1,980 bits stay with
  Kronecker substitution.
- Sparse lifting falls back to the dense method when the corrections have
  dense coefficients, and repeats its work for each prime.
- Factoring modulo `p` stays with Berlekamp's algorithm. The primes are
  rarely above 61, where its vector code is fast; the algorithms of von
  zur Gathen and Shoup (1992) and Kaltofen and Shoup (1998) should win only
  for degrees of several thousands.
- Not written: a complete truncated transform, multipoint evaluation by
  product trees, and the gcds of Ben-Or and Tiwari's type (Hu and Monagan
  2016).

## Open choices

1. **Which product do callers outside searches get?** `multiply` keeps its
   proof and its old speed, so an expanded product of two long polynomials
   gains nothing yet. Recommendation: accept `multiply_fast` (Rust,
   **proposed** name) and call it from the operations whose results a checker
   multiplies back. The alternative, choosing
   inside `multiply`, would put the transforms under the proved checkers.
2. **Big integers from the same transforms.** The portable
   `Integer::multiply` is Karatsuba's. Three primes give a product of
   integers in quasi-linear time. Recommendation: do this next, in the
   arithmetic crate.
3. **Form of the first prime for later primes.** The supports found modulo
   the first prime could replace the guesses modulo the others.
   Recommendation: after measuring how often a second prime is needed.

## Sources

- G. E. Collins, "The calculation of multivariate polynomial resultants",
  1971.
- J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, sections 9.1
  and 11.1.
- D. Harvey, "Faster arithmetic for number-theoretic transforms", 2014.
- J. van der Hoeven, "The truncated Fourier transform and applications", 2004.
- M. van Hoeij, "Factoring polynomials and the knapsack problem", 2002.
- M. Monagan and B. Tuncer, "Using sparse interpolation in Hensel lifting",
  2016, and "Sparse multivariate Hensel lifting", 2018.
- J. M. Pollard, "The fast Fourier transform in a finite field", 1971.
- P. S. Wang, "An improved multivariate polynomial factoring algorithm", 1978.
- R. Zippel, "Probabilistic algorithms for sparse polynomials", 1979, and
  "Interpolating polynomials from their values", 1990.
