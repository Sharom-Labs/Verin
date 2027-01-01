# Integration of algebraic functions

**Proposed.** The code in `crates/algebraic-functions` follows this page. It was written
before it was first compiled. `crates/integration/src/algebraic_function` reads and writes
expressions for it. No method of `integrate` uses it, and nothing here changes a public name,
default, or text. What the owner has to decide is under
[open choices](#open-choices).

The page is about the pure algebraic case of Risch's problem: given an algebraic function
$f$ over $\mathbb{Q}(x)$, find an elementary function whose derivative is $f$, or prove that
there is none. Every answer is one of three, and the third is never reported as the second:

| Answer | What it says |
|---|---|
| `Elementary` | An integral, checked by its derivative before it is returned |
| `NotElementary` | A proof by one of three [obstructions](#what-each-step-proves) |
| `Incomplete` | A limit on work or an unsupported case, with the reason |

## The theory in one paragraph

Let $E$ be the field of the algebraic functions involved, $C$ its curve, and
$\omega = f\,dx$. By Liouville's theorem (Trager 1984, chapter 3; Bronstein 1998, section 1),
$\omega$ has an elementary integral exactly when

$$\omega = dv + \sum_i c_i \frac{du_i}{u_i}, \qquad v \in E,\quad c_i \in \overline{\mathbb{Q}},\quad u_i \in \overline{\mathbb{Q}}E^*.$$

Hermite reduction finds $v$. The residues of $\omega$ determine divisors, and the $u_i$ are
functions whose divisors are multiples of those. Whether such a function exists is the
question whether a point of the Jacobian variety has finite order, and that is decided by
counting on the curve modulo primes.

## Algorithm

### 1. The field and its basis

Everything after this step uses only a `FunctionField`: an integral basis
$b_0 = 1, b_1, \dots, b_{n-1}$ of $O$, the integral closure of $K[x]$ in $E$, by the products
$b_i b_j$, and integers $\delta_j$ with

$$\textstyle\sum c_j b_j \text{ has a pole of order} \le m \text{ at infinity} \iff \deg c_j + \delta_j \le m \text{ for all } j$$

(orders counted in units of the ramification index). A basis with this property is called
*normal* (Trager 1984, chapter 2; Hess 2002, section 5). Two facts come free:

- the number of $\delta_j = 0$ is the degree of the field of constants of $E$, so the curve
  is absolutely irreducible exactly when $\delta_0$ is the only zero;
- the genus is $g = 1 - n + \sum \delta_j$.

**One root, $y^n = f(x)$.** With $z$ a rational multiple of $y$ and
$z^n = c \prod g_r^r$, $0 < r < n$, the $g_r$ monic, square-free, and coprime, the basis is
explicit: $b_j = z^j / \prod g_r^{\lfloor rj/n \rfloor}$,
$\delta_j = j \deg(z^n)/n - \sum \lfloor rj/n \rfloor \deg g_r$, and
$b_j'/b_j = \sum \frac{rj \bmod n}{n} \frac{g_r'}{g_r}$. If only powers of $y^d$ occur, the
field of $y^d$ is used. The equation is irreducible over $\overline{\mathbb{Q}}(x)$ exactly
when $\gcd(n, \text{all } r) = 1$ (Kummer theory).

**Several roots, nested roots, and any other equations.** The input is a tower
$y_1, y_2, \dots$, each with a monic equation over the ones before it. The monomials in the
scaled $y_i$ span an order, and the Round 2 algorithm (Ford 1978; Cohen 1993, section 6.1;
Trager 1984, chapter 2) enlarges it to $O$: for the product $q$ of the primes whose square
divides the discriminant, and the radical $J$ of $qR$, replace $R$ by
$\{z : zJ \subseteq J\}$ until nothing changes. In characteristic zero $J$ is the kernel of
the trace form modulo $q$. Reducing the basis at infinity makes it normal. **No primitive
element is computed**, which would have larger coefficients; the constants' field is the
only place that needs one.

**Coordinate.** With $x = a + 1/t$ for the first $a$ of $0, 1, -1, 2, \dots$ that is neither a
branch point nor a pole of $f$, the point $t = \infty$ is unramified and $\omega$ is regular
there. Then ideals of $O$ describe all divisors that occur. For one root the change is
skipped when $x = \infty$ already has both properties.

The trace $\mathrm{Tr}(f)/n$ is a rational function. It is split off first and left to the
rational integrator.

### 2. Hermite reduction

`hermite::reduce` writes $f = g' + h$ with $h$ having a square-free denominator. For a factor
$V^m$ of the denominator $U V^m$, it solves a linear system modulo $V$ for the coordinates
of the term over $V^{m-1}$ (Trager 1984, chapter 4; Bronstein 1998, section 2.1). The
solution is taken modulo $V$, so **every coordinate of $g$ is a proper fraction**, which
makes $g$ unique.

Bronstein's lazy version avoids an integral basis by enlarging the order only when a system
is singular. For one root the basis costs nothing, and all later steps need it, so the lazy
version is not used.

At infinity: if the integral is elementary, then $v - g$ has no finite pole, so it has
polynomial coordinates $r_j$; $v$ is regular at infinity; and as the $g_j$ are proper and
$\delta_j \ge 1$ for $j \ge 1$, all $r_j$ vanish but $r_0$, which is a constant. So $v = g$, and
$h\,dx$ must be regular at infinity: $\deg h_j + \delta_j \le -2$ for every $j$.

### 3. Residues and their divisors

Write $h = H/D$ with $H \in O$ and $D$ square-free. At a place $P$ over a root of $D$ with
ramification index $e_P$, the residue is $e_P\,\rho(P)$ with $\rho = H/D'$. The values of $\rho$
are the roots of the minimal polynomial of $H/D'$ in the algebra $O/(D)$, found by linear
algebra for each irreducible factor of $D$ (zero is dropped: at ramified places $H/D'$ can be
nilpotent). The divisor of a value $\rho$ is

$$\delta_\rho = \sum_{\rho(P) = \rho} e_P\,P, \qquad \text{the ideal } \left(D,\ (H - \rho D')^n\right).$$

The values are put into one number field $L = \mathbb{Q}(s)$ (Trager 1976 for factoring), and
integer row reduction gives a basis $\beta_1, \dots, \beta_k$ of the group they generate,
$\rho = \sum_j n_{\rho j} \beta_j$. With $D_j = \sum_\rho n_{\rho j}\,\delta_\rho$, the residue
divisor of $\omega$ is $\sum_j \beta_j D_j$, and each $D_j$ has degree 0.

### 4. Torsion

**Lemma.** If $\omega$ has an elementary integral, a multiple of every $D_j$ is principal.
Comparing residues, $\sum \beta_j D_j = \sum c_i (u_i)$. Apply a $\mathbb{Q}$-linear map
$\lambda_j : \overline{\mathbb{Q}} \to \mathbb{Q}$ with $\lambda_j(\beta_i) = \delta_{ij}$:
$D_j = \sum \lambda_j(c_i) (u_i)$. The multiple is principal over $L$ if it is over
$\overline{\mathbb{Q}}$, since the dimension of a Riemann–Roch space does not change with the
field of constants.

*Principal or not.* An ideal of degree 0 is principal exactly when its basis reduced at
infinity (weak Popov form, Mulders and Storjohann 2003; Hess 2002) has an element without a
pole at infinity; that element is the function.

*The order.* Reduction at a prime $\mathfrak{p}$ of good reduction over $p$, unramified in $L$
and $p \ge 3$, is injective on all torsion, $p$-torsion included (Katz 1981, appendix). So
the order $N$ of the class modulo $\mathfrak{p}$ is the only possible order over $L$:

1. Find the order modulo the first good prime, trying $1, 2, 3, \dots$.
2. Compare with a second good prime. Different orders: **not torsion**.
3. Otherwise test whether $N D_j$ is principal over $L$. If not: **not torsion**.

There is no bound on the order in the argument; the limit on the search gives `Incomplete`.

*Good reduction* is checked and not assumed. The conditions at $p$: $p > n$ and $p$ odd; the
products $b_i b_j$ are $p$-integral; the discriminant $\Delta$ of the basis is $p$-integral
with a $p$-unit as leading coefficient; the square-free part of $\Delta$ stays square-free
modulo $p$; and the modulus of $L$ stays square-free and has a root modulo $p$. Then the
basis reduces to a normal integral basis, ramification is tame and the branch points stay
apart, and Abhyankar's lemma (SGA 1, XIII.5) gives a smooth model. The proof is in
`torsion/reduction.rs`. The ideals' Hermite forms must be $p$-integral too, so that the
reduced ideal is the ideal of the reduced divisor.

### 5. The answer

With $N_j D_j = (u_j)$, the differential $h\,dx - \sum (\beta_j/N_j)\,du_j/u_j$ has no poles. It is
zero, or there is no elementary integral. In the first case

$$\int f\,dx = g + \sum_j \frac{\beta_j}{N_j} \log u_j + \frac1n \int \mathrm{Tr}(f)\,dx .$$

## What each step proves

| Obstruction | Statement |
|---|---|
| `SecondKind` | A pole at infinity is left that no function of $E$ removes |
| `NotTorsion` | Two primes of good reduction with different orders, or one with the order $N$ while $N D_j$ is not principal |
| `FirstKind` | The differential left has no poles and is not zero |

`NotTorsion` carries the primes and orders, so the finding can be repeated.

## Certificates

An integral is checked in the input's own algebra
$A = L(x)[y_1, \dots]/(\text{equations})$ with its basis of monomials. With $r$ the rational
part, the identity is free of inverses:

$$\sum_i c_i\,u_i' \prod_{k \ne i} u_k = (f - r - g') \prod_k u_k .$$

`verify` computes both sides. It shares no step with the algorithm: no integral basis, no
change of coordinate, no divisor. After clearing denominators it is an identity of
polynomials in $x$, $s$, and the $y_i$ modulo the defining equations, so a Lean certificate
needs the cofactors of those equations, `ring`, and the derivative rules for $y_i$. It is a
statement on the surface; [where it holds for principal roots](#branches-and-conditions) is a
separate statement.

A `NotElementary` has no certificate in Lean yet. It would need Liouville's theorem for
algebraic functions and injectivity of reduction on torsion.

## Branches and conditions

The identity holds for every choice of branches that satisfies the equations. Roots are
never split or merged: the reading uses only $f^{p/q} = (f^{1/q})^p$, which holds for
principal powers ($f \ne 0$ when $p < 0$), and roots of different radicands stay different
functions. If they depend on each other, as $\sqrt{x}$ and $\sqrt{4x}$ do, the curve is
reducible and the answer is `Incomplete`.

With principal roots the result is an antiderivative

- where no radicand is in $(-\infty, 0]$, so that every root is differentiable. Along the
  real line an interval with a negative radicand is fine too, if the radicand is real
  there: the root's argument is constant;
- where no denominator of $g$, of a $u_j$, or of the integrand vanishes;
- where no $u_j$ is zero, and, for a complex principal logarithm, $u_j \notin (-\infty, 0]$.

**Real form.** $L$ is a splitting field, so all of its embeddings are real or none is.

- All real: $\beta \log |u|$ where the roots are real, that is, where the radicands are
  positive.
- $L = \mathbb{Q}(\sqrt{-d})$: with $u = A + \sqrt{-d}\,B$ and $\beta/N = \alpha + \gamma\sqrt{-d}$,
  the real part is $\frac{\alpha}{2} \log(A^2 + d B^2) - \gamma\sqrt{d}\,\arctan(\sqrt{d}\,B/A)$. This
  adds the condition $A \ne 0$, where the arctangent jumps.
- Other fields: complex principal logarithms.

The expression gets the guard "radicand $> 0$" for every root when a real form is used, then
every guard that its own derivative needs. It is returned only if the independent derivative
check of `integrate` confirms it with those guards.

## Limits on work

Each is a field of `Limits` and has its own `IncompleteReason`.

| Limit | Default | What is counted |
|---|---|---|
| `field_degree` | 16 | $[E : \mathbb{Q}(x)]$ |
| `residue_field_degree` | 8 | $[L : \mathbb{Q}]$ |
| `pole_dimension` | 96 | $n$ times the degree of a factor of $D$ |
| `divisor_degree` | 1,000 | Degree of the zeros of $N D_j$ |
| `torsion_order` | 250 | The search modulo a prime |
| `prime` | 1,000 | The largest prime tried |

Every loop over polynomials checks the `Run`, so cancellation and time limits work as
elsewhere.

## Worked examples

The orders, genera, and functions were computed with a separate prototype of this algorithm.
The derivative identities of the first two can be checked by hand as shown.

**1. Genus 2.** $\omega = \dfrac{(3x^5 + 2)\,dx}{y\,(x^5 - x^2 - 1)}$, $y^2 = x^5 - 1$. The
denominator is $y^2 - x^2 = (y - x)(y + x)$. The residues are $\pm 1$, at the five zeros of
$y - x$ and the five of $y + x$. The difference of these divisors has order 1 modulo 3, and it
is principal: $u = (y - x)/(y + x)$ up to a constant. Check, with $2 y y' = 5 x^4$:
$$\frac{u'}{u} = \frac{2 (x y' - y)}{y^2 - x^2} = \frac{5x^5 - 2 (x^5 - 1)}{y\,(y^2 - x^2)}
= \frac{3x^5 + 2}{y\,(x^5 - x^2 - 1)}.$$

**2. Order 3.** $\omega = dx/(x y)$, $y^2 = x^3 + 1$, genus 1. The residues are $\pm 1$ at
$(0, \pm 1)$. The class of $(0,1) - (0,-1)$ has order 3 modulo 5 and modulo 7, and
$u = (y - 1)/(y + 1)$ has the divisor $3(0,1) - 3(0,-1)$:
$$\int \frac{dx}{x\sqrt{x^3 + 1}} = \frac13 \log\left|\frac{\sqrt{x^3+1} - 1}{\sqrt{x^3+1} + 1}\right|,
\qquad \frac13 \cdot \frac{2y'}{y^2 - 1} = \frac13 \cdot \frac{3x^2}{y\,x^3} = \frac{1}{x y}.$$

**3. Order 8.** $\omega = x\,dx/y$, $y^2 = x^4 + 10x^2 - 96x - 71$ (Chebyshev's integral). The
residues are $\pm 1$ at the two points at infinity. Their difference has order 8 modulo 5 and
modulo 7, and $8D = (u)$ with
$$u = (x^6 + 15x^4 - 80x^3 + 27x^2 - 528x + 781)\,y - (x^8 + 20x^6 - 128x^5 + 54x^4 - 1408x^3 + 3124x^2 + 10001),$$
so the integral is $\mp\frac18 \log u$.

**4. Not elementary by torsion.** The same with $-72$ in place of $-71$. The class of the two
points at infinity has order 3 modulo 7 and order 13 modulo 11. Both primes are of good
reduction, so the class is not torsion, and $\int x\,dx/\sqrt{x^4 + 10x^2 - 96x - 72}$ is not
elementary.

**5. Not elementary by kind.** $y^2 = x^3 + 1$. $dx/y$ is not zero and has no pole:
`FirstKind`. $x\,dx/y$ has, at the one point over infinity, a double pole that is not a
derivative's: `SecondKind`. But $x^2\,dx/y = d(\frac23 y)$.

**6. Nested roots.** $\int \sqrt{x + \sqrt{x}}\,dx$: degree 4, $\delta = (0, 1, 1, 1)$, genus 0,
one logarithm with a function of order 1.

## What the first version covers

Covered:

- coefficients in $\mathbb{Q}$, and algebraic functions of total degree at most 16: one root,
  several roots, nested roots, and roots of any monic equation;
- residues in any number field of degree at most 8 that splits their polynomials;
- all three proofs that no elementary integral exists.

Not covered (`Incomplete`, or not read at all):

- parameters in the integrand, and constants such as $\sqrt2$ or $\pi$ in it;
- curves that are reducible over $\mathbb{C}$;
- roots over transcendental functions, the mixed case. `hermite::reduce`,
  `BasisDerivatives`, and `Superelliptic::function_field` take any `Derivation` for it. What
  is missing is the residue criterion and the polynomial part over a tower;
- elliptic integrals in closed form;
- simplifying the functions $u_j$. They are correct and can be much longer than needed.

Work grows fastest in step 3 of the torsion test, in ideal products over $L$ for a large
degree times order. Computing the function of $N D_j$ modulo primes and lifting it, or as a
product of small functions as Davenport's and Trager's methods for the order do, would be
the next improvement.

## Comparison with FriCAS

From its source, version as read in 2026-12, under its BSD license: `intalg.spad`,
`intef.spad`, `pfo.spad`, `divisor.spad`, `intaf.spad`, `curve.spad`, `intclos.spad`. Nothing of its code
was copied or translated. It is the most complete implementation known, and its gaps below are
about reporting and special cases rather than about wrong integrals.

| Step | FriCAS | Its gaps | Verin |
|---|---|---|---|
| Integral basis | Trager's algorithm; normal at infinity | | The same for any tower; explicit for one root |
| Several roots | Primitive element | Coefficients usually grow | Any order of monomials, no primitive element |
| Hermite reduction | Integral basis; change of variable so that the integrand is integral at infinity | What is not integral at infinity afterwards is returned unevaluated, without saying that this is a proof | `SecondKind` as a proof |
| Residues | Resultant; special cases: rational residues, pairs, even polynomials, pure cubes, and a trace argument that assumes a doubly transitive Galois group | Errors "implementation incomplete" (constant residues, irrational residues, several nonlinear factors, trace zero) | One method: splitting field and a basis over $\mathbb{Z}$, with a limit on the degree |
| Torsion | Orders modulo one or two primes, then the function | No limit on the search for the order; one prime over a number field; a failure does not say whether it is a proof | Two primes in every case, conditions for good reduction checked with a proof, limits, and the evidence in the answer |
| Divisors | Ideals with an integral basis; faster code for hyperelliptic curves | Errors for singular points and some hyperelliptic cases | One representation, no special cases; slower on hyperelliptic curves |
| Parameters | Replaced by random integers for the torsion test | The order found that way is a guess, which the function then confirms; a failure proves nothing | Not covered |
| Mixed case | Logarithmic terms by a heuristic over an algebraic field | Errors "implementation incomplete" otherwise | Not covered; the interface is ready |
| Elliptic integrals | Given for square roots of cubics and quartics | | Not covered |
| Answer | Unevaluated integral, or an error | Three outcomes look alike | `Elementary`, `NotElementary`, or `Incomplete` with the reason |

To match it: parameters, the mixed case, and elliptic integrals. Already better: irrational
residues, proofs kept apart from giving up, and limits. The comparison of answers still has to
be measured. The integration files of Hebisch and Blake are good test data for that.

## Comparison with the substitution search in Bela

Bela's `bela-substitution` (after Blake, arXiv:2004.04910) looks for one substitution
$u = N(x)/(M(x)\,y)$ that turns the integrand into a rational function of $u$.

| | Bela's search | This page |
|---|---|---|
| Functions | One root of index 2, 3, or 4; `nested` handles some roots within roots and symbolic exponents | Any tower up to the limit |
| Bounds | $\deg N \le 8$, $M$ from few factors | None on the answer; limits on work |
| Parameters | Yes, in the coefficients | No |
| Answers | Short, as the substitution is short | Sometimes long |
| Several unrelated logarithms | No: one substitution gives all of them | Yes |
| No answer | Says nothing | A proof, or a reason |

They complement each other. A caller that wants both should search for a substitution first,
for the shorter answer and for parameters, and use this algorithm for the decision. The search
is not reused here, since none of its steps is one of this algorithm.

## Open choices

1. **Use in `integrate`.** Whether `auto` and `"risch"` should call this, and in which order
   with Rubi's rules and the charts. Recommendation: after both, since their answers are
   shorter, and before giving up.
2. **Saying "not elementary" to the user.** The `risch` method already records a proof for
   towers. Recommendation: the same record with the three obstructions above; the texts are
   to be approved.
3. **The crate.** `verin-algebraic-functions` is a new crate in the layer without expressions,
   beside `polynomials`, so that each layer is tested alone. It has its own small `Field` and
   `Polynomial`, as `crates/integration` does; merging the two is a change to code that others
   work on, so it is left for later. The alternative is a module of `integration`.
4. **Limits.** The defaults above are guesses until measured.
5. **Shorter functions.** Whether to spend work on simplifying $u_j$ before returning them.
6. **Parameters.** Generic answers with conditions need a decision on how to state a torsion
   order that holds only for special values. Recommendation: integrals with parameters only
   when the certificate confirms them, and never a proof that there is none.
7. **Elliptic integrals** as an answer to `NotElementary` for square roots of cubics and
   quartics.

## References

- M. Bronstein, *Symbolic Integration Tutorial*, ISSAC 1998; *Integration of elementary
  functions*, J. Symbolic Computation 9 (1990).
- H. Cohen, *A Course in Computational Algebraic Number Theory*, Springer 1993.
- J. H. Davenport, *On the Integration of Algebraic Functions*, LNCS 102, Springer 1981.
- P. Domich, R. Kannan, L. Trotter, *Hermite normal form computation using modulo determinant
  arithmetic*, Math. of Operations Research 12 (1987).
- D. Ford, *On the computation of the maximal order in a Dedekind domain*, thesis, Ohio State
  1978.
- A. Grothendieck, *SGA 1*, exposé XIII.
- F. Hess, *Computing Riemann–Roch spaces in algebraic function fields and related topics*,
  J. Symbolic Computation 33 (2002).
- N. Katz, *Galois properties of torsion points on abelian varieties*, Inventiones 62 (1981).
- T. Mulders, A. Storjohann, *On lattice reduction for polynomial matrices*, J. Symbolic
  Computation 35 (2003).
- J. Silverman, *The Arithmetic of Elliptic Curves*, 2nd edition, Springer 2009.
- B. Trager, *Algebraic factoring and rational function integration*, SYMSAC 1976;
  *Integration of Algebraic Functions*, thesis, MIT 1984.
