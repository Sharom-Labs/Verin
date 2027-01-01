# Integration of algebraic functions

**Status (2027-01-01): built and tested.** `integrate` uses it as its last method, for
[elementary answers only](#use-in-integrate). The proofs that no elementary integral exists
and the elliptic normal forms have no public name: their interface, and the sentences that a
user would read, are [open choices](#open-choices).

The page is about the pure algebraic case of Risch's problem: given an algebraic function
$f$ over $K(x)$, with $K = \mathbb{Q}$ or $K = \mathbb{Q}(a, b, \dots)$ for letters, find an
elementary function whose derivative is $f$, or prove that there is none. Every answer is one of three, and the third is never reported as the second:

| Answer | What it says |
|---|---|
| `Elementary` | An integral, checked by its derivative before it is returned |
| `NotElementary` | A proof by one of three [obstructions](#what-each-step-proves), confirmed by a [second proof](#the-second-proof) |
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
$\rho = \sum_j n_{\rho j} \beta_j$, chosen with small $n_{\rho j}$. With $D_j = \sum_\rho n_{\rho j}\,\delta_\rho$, the residue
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

1. Find the order modulo the first good prime, trying $1, 2, 3, \dots$. Each class is kept as an
   ideal of bounded degree that is reduced after every addition (Hess 2002, section 8), so a
   step costs the same at 200 as at 2.
2. Compare with up to three more good primes. Different orders: **not torsion**.
3. Otherwise look for the function of $N D_j$. Over $L$ the ideal powers have huge coefficients,
   so the function is computed modulo primes below $2^{31}$ that split completely in $L$, and
   lifted by the Chinese remainder theorem and rational reconstruction (Wang 1981). If the
   multiple is not principal modulo one of them, it is not over $L$: **not torsion**.
4. What was lifted is a candidate. The derivative of the whole answer proves it. If that fails,
   the function is computed over $L$.

Products of ideals over $L$ have huge coefficients, so the divisors stay formal sums
$\sum n_\rho \delta_\rho$ and are multiplied out only modulo primes. Each $\delta_\rho$ is reduced
by reducing the differential itself. That this is the reduction of the divisor follows from the
degrees: over all values $\rho$, zero included, they must still add up to $n \deg D$.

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

Without letters, the identity $\omega = \sum (\beta_j/N_j)\,du_j/u_j$ is first compared modulo a
large prime, where the functions are cheap. One failure at a place of good reduction proves that no
elementary integral exists, before any function over $L$ is computed.

With $N_j D_j = (u_j)$, the differential $h\,dx - \sum (\beta_j/N_j)\,du_j/u_j$ has no poles. It is
zero, or there is no elementary integral. In the first case

$$\int f\,dx = g + \sum_j \frac{\beta_j}{N_j} \log u_j + \frac1n \int \mathrm{Tr}(f)\,dx .$$

## What each step proves

| Obstruction | Statement |
|---|---|
| `SecondKind` | A pole at infinity is left that no function of $E$ removes |
| `NotTorsion` | Two places of good reduction with different orders, or one with the order $N$ while $N D_j$ is not principal |
| `FirstKind` | The differential left has no poles and is not zero |

`NotTorsion` carries the places and orders, so the finding can be repeated.

### The second proof

No claim rests on one computation. `confirmation.rs` proves it again, in the input's own algebra of
monomials, without Hermite reduction, divisors, or orders. In characteristic $p$ with $D = d/dx$, the
Cartier operator $C$ with $C(h)^p = -D^{p-1}h$ maps $v'$ to 0 and $u'/u$ to itself (Jacobson 1937).
For $h = v' + \sum c_i\,u_i'/u_i$ with $c_i \in \mathbb{F}_{p^m}$ this gives

$$C^{m+1}(h) = C(h).$$

An elementary integral reduces to such a sum at a prime of good reduction above the
number of its poles, unless $p$ divides the order $N$ of a class, and $m = [L : K]$ will do. By Weil's
bound at the smallest good place, over $q$, $N \le (1 + \sqrt q)^{2g}$. When the identity fails at primes
whose product is larger than these bounds together, there is no elementary integral. If it does not
fail often enough below `confirmation_prime`, the answer is `Incomplete` and not a claim.

Some true claims are lost that way. On $y^3 = -x^3 + 3x^2 - 1$ no differential $f(x)\,y^2\,dx$ is
without poles, so the identity holds at every prime for those with only simple poles, elementary or
not.

## Letters

Symbols in the integrand are independent letters, and everything above runs over
$K = \mathbb{Q}(a, b, \dots)$. Residues, factoring, and the splitting field are over $K$. A place
of good reduction is then a prime $p$ with an integer for each letter: reduction modulo a
maximal ideal of $\mathbb{Z}[a, b, \dots]$, or first at the values and then modulo $p$. Both steps
are injective on torsion where the conditions for good reduction hold: the first in
characteristic 0 (Serre and Tate 1968, section 1, lemma 2), the second as before. So different
orders at two places prove that the class is not torsion **for the letters**.

What each answer says about numbers in place of the letters differs:

| Answer with letters | For values |
|---|---|
| `Elementary` | Holds at every value where nothing in the integrand and in the integral becomes undefined, by continuity. An argument of a logarithm must not vanish on any branch, so its norm is asked about: $x + \sqrt{x^2 + a}$ needs $a \ne 0$ |
| `FirstKind`, `SecondKind` | No elementary integral at any value where none of finitely many polynomials vanishes |
| `NotTorsion` | **Nothing.** The answer is for independent letters only |

*First and second kind.* The proof is a computation. It takes the same path for values at which
no element vanishes that was found to be nonzero on the way. `ParameterField` records these
elements, and the conditions are that their irreducible factors do not vanish. Two more things
are recorded. The denominators of the stored input are: $1/(ax + 1)$ is kept as
$a^{-1}/(x + a^{-1})$, and a computation with that says nothing about $a = 0$. And so is the
discriminant of the modulus of the residue field, since an element $c(s) \ne 0$ can vanish at a
special value for one root $s$, but not for all of them while they are distinct. These are
sufficient conditions, computed exactly; some of the values they leave out can be harmless. With
one letter, `parametric::exceptions` puts in each rational value that is left out and
integrates again, so that every rational value has an answer: $\int dx/\sqrt{x^3 + a}$ is not
elementary for $a \ne 0$, and is $-2/\sqrt{x}$ for $a = 0$. Irrational exceptional values are
listed by their polynomials and not decided.

*Torsion.* Specialization is injective on torsion, so a multiple that is principal for the
letters stays so. The other direction is false: a class of infinite order becomes torsion at
special values. $\int x\,dx/\sqrt{x^4 + 10x^2 - 96x - a}$ is not elementary for the letter $a$, and is
elementary for $a = 71$. Silverman (1983, theorem C) proves injectivity at all values of large
height, for a family without constant part. His bound is not computed here and the hypothesis is
not checked, so this theorem is not used. Masser and Zannier (2010) prove
finiteness for two independent sections, which is another question. `exceptions` therefore refuses,
and a caller has to put in the value first.

Other constants, such as $\sqrt2$, $\pi$, or $\sin 1$, are read as letters too. An integral is right
for any values of its letters. A proof that there is none would need their independence, so the
answer is `DependentConstants` instead.

## Legendre's normal forms

`legendre::legendre_form` is an optional answer after `NotElementary`, for
$\int R(x)\,dx/\sqrt{P(x)}$ with a square-free cubic or quartic $P$ and rational coefficients, along
the real line. The steps are those of Labahn and Mutrie (1997). Instead of factoring $P$ into
real quadratics, they start from a fixed point of an involution.

1. **Coordinate.** An involution of the line that permutes the four branch points in pairs has two
   fixed points. They are roots of the covariant $B^3 - 4ABC + 8A^2D$ of degree at most 6, where
   $A = P$, $B = P'$, $C = P''/2$, and $D = P^{(3)}/6$. For such a point $p$, with $c = -B/(4A)$ there and
   $v = (x - p)/(1 - c(x - p))$: $dx/\sqrt P = dv/\sqrt{G(v^2)}$ with a quadratic $G$. All constants are in
   $\mathbb{Q}(p, \sqrt{\operatorname{disc} G})$, of degree at most 12, a real field in which signs are decided
   exactly. A real $p$ is taken with $\operatorname{disc} G > 0$ and $P > 0$ at it or at its partner.
2. **Reduction.** The part of the integrand even in $v$ is reduced with derivatives of
   $v\,h(v^2)\sqrt G$ to $1$, $v^2$, and $1/(v^2 - n)$. The odd part is elementary.
3. **Normal form**, by the signs of the roots of $G = d(V - V_1)(V - V_2)$:

| Roots | $\sin\varphi$ | $m$ | $\kappa^{-2}$ |
|---|---|---|---|
| $0 < V_1 < V_2$ | $v/\sqrt{V_1}$ | $V_1/V_2$ | $d V_2$ |
| $V_1 = -f < 0 < V_2$ | $v\sqrt{(V_2 + f)/(V_2(v^2 + f))}$ | $V_2/(V_2 + f)$ | $-d(V_2 + f)$ |
| $V_1 = -f_1 < V_2 = -f_2 < 0$ | $v/\sqrt{v^2 + f_2}$ | $1 - f_2/f_1$ | $d f_1$ |

Then $dv/\sqrt G = \kappa\,d\varphi/\sqrt{1 - m\sin^2\varphi}$ and $0 < m < 1$. In each row $\sin\varphi$ increases from
$-1$ to $1$ on a whole interval with $G > 0$. So the amplitude stays in $(-\pi/2, \pi/2)$, where
Verin defines the incomplete integrals, and no formula jumps inside an interval. This is
why $\cos\varphi = \dots$, the usual choice for two real branch points, is not used: its amplitude runs to
$\pi$.

- Four real branch points give two pieces, for $v^2 < V_1$ and for the other interval. Two give one.
  None gives one with a gap at the point $v = \infty$. Constants of integration of different
  pieces are unrelated.
- A pole inside the interval would put the characteristic $\nu$ above 1, past the cut of
  $\Pi$. There $\Pi(\nu) + \Pi(m/\nu) = F + {}$a logarithm is used, and every characteristic is below 1.
- Each form is checked before it is returned: the derivative is an identity of rational functions of
  $x$ over the real field, in `legendre/certificate.rs`, and shares no step with the reduction. With
  Mathlib's `intervalIntegral.integral_hasDerivAt_right` for the three defining integrals, the
  identities would give a formal proof.

Refused with a reason: a radicand of another degree or with a square factor, one without positive
values, and poles outside $\mathbb{Q}(p)$.

**Genus 2.** In general a hyperelliptic integral has no normal form of this kind. But when
$P(x) = Q(t)$ with $t = (x - c)^2$ and $\deg Q = 3$, the classical reduction (Jacobi 1832) gives two
elliptic integrals: with $R = e(t) + (x - c)\,o(t)$,
$$\int \frac{R\,dx}{\sqrt P} = \operatorname{sign}(x - c)\int\frac{e\,dt}{2\sqrt{t\,Q(t)}} + \int\frac{o\,dt}{2\sqrt{Q(t)}}.$$
`legendre::even_forms` does this, and for $\deg Q = 4$ when $e = 0$. Everything else of degree above 4
is refused. Other involutions, such as $x \mapsto 1/x$, are not looked for.

**Example.** $\int dx/\sqrt{1 - x^4} = \frac{1}{\sqrt2}\,F\!\left(\arcsin\frac{\sqrt2\,x}{\sqrt{1 + x^2}} \,\Big|\, \frac12\right)$ for
$1 - x^4 > 0$.

## Classical criteria

Goursat (1887): $\int f\,dx/\sqrt P$ is elementary when $f(\sigma x) = -f(x)$ for an involution $\sigma$ that
permutes the branch points. Chebyshev (1853): $\int x^m(1 + x^n)^p\,dx$ is elementary exactly when $p$,
$(m+1)/n$, or $(m+1)/n + p$ is an integer. Neither has code of its own. Both have to come out
of the general method, and the tests check that on both sides of the criterion.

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
- None real: $L$ is normal, so complex conjugation for a suitable embedding is an
  automorphism $\tau$, found among the roots of the modulus in $L$. Let $F = \mathbb{Q}(\theta)$ be its
  fixed field and $L = F(\delta)$ with $\delta = s - \tau(s)$ and $d = -\delta^2 > 0$. With $u = A + \delta B$ and
  $\beta/N = \alpha + \gamma\delta$ over $F$, the real part of $\frac{\beta}{N}\log u$ is
  $\frac{\alpha}{2} \log(A^2 + d B^2) - \gamma\sqrt{d}\,\arctan(\sqrt{d}\,B/A)$. This
  adds the condition $A \ne 0$, where the arctangent jumps. Any real root of the minimal
  polynomial of $\theta$ can be taken.
- With letters, the same when the modulus has no letters in it and the letters are real.
  Otherwise whether the constants are real depends on the values, and the logarithms are
  complex and principal.

The expression gets the guard "radicand $> 0$" for every root when a real form is used, then
every guard that its own derivative needs. It is returned only if the independent derivative
check of `integrate` confirms it with those guards.

## Limits on work

Each is a field of `Limits` and has its own `IncompleteReason`.

| Limit | Default | What is counted |
|---|---|---|
| `field_degree` | 16 | $[E : \mathbb{Q}(x)]$ |
| `residue_field_degree` | 24 | $[L : K]$ |
| `pole_dimension` | 96 | $n$ times the degree of a factor of $D$ |
| `divisor_degree` | 1,000 | Degree of the zeros of $N D_j$ |
| `torsion_order` | 250 | The search at a place |
| `prime` | 1,000 | The largest prime tried |
| `confirmation_prime` | 2,000 | The largest prime of the second proof; 0 for integrals only |

Besides these, a field can carry an `Allowance`: a number of products of machine words. Every
product, common divisor, and factorization takes its cost from it, before it is done. It is counted
and not timed, so an answer does not depend on the machine. As an operation makes about as many
words as it costs, or fewer, the allowance bounds memory as well.

Every loop over polynomials checks the `Run`, so cancellation and time limits work as
elsewhere.

## Use in `integrate`

The method `auto` comes here last, for what the algorithms, Rubi's rules, and the changes of
coordinates left, so no answer that existed before is changed. The sum of these terms is tried
first, since it can be elementary when its terms are not. It uses smaller limits (degree 8 for the
functions and for the residues), the allowance 2,000,000, and no proofs. In 3,000 random cases an
attempt took at most 0.5 s and 6 MB, half of them less than 30 ms.

An answer must pass the independent derivative check, like that of any other method. It gets the
domain of the parameters of the integrand, which the reading forgets when they cancel. For
$\int dx/\sqrt{x^2 + a} = \log|x + \sqrt{x^2 + a}|$ no condition $a \ne 0$ is stated: at $a = 0$ and
$x < 0$ the logarithm itself has no value, and at $x > 0$ the answer is right.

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

- coefficients in $\mathbb{Q}$ or with letters, and algebraic functions of total degree at most 16:
  one root, several roots, nested roots, and roots of any monic equation;
- residues in any field of degree at most 24 over $K$ that splits their polynomials, with a
  real form when it has no real embedding;
- all three proofs that no elementary integral exists;
- elliptic integrals over $\mathbb{Q}$ in Legendre's normal forms.

Not covered (`Incomplete`, or not read at all):

- proofs with constants such as $\sqrt2$ or $\pi$: algebraic numbers in the integrand are not
  read as elements of a number field;
- values of the letters at which a class becomes torsion;
- curves that are reducible over $\mathbb{C}$;
- roots over transcendental functions, the mixed case. `hermite::reduce`,
  `BasisDerivatives`, and `Superelliptic::function_field` take any `Derivation` for it. What
  is missing is the residue criterion and the polynomial part over a tower;
- normal forms with letters, whose signs would have to be known, and for curves of genus above 1 without a symmetry;
- simplifying the functions $u_j$. They are correct and can be much longer than needed.

**Speed.** What costs most, and what is done about it:

| Step | Method |
|---|---|
| The order of a class | Bounded ideals instead of powers |
| The function of a multiple | Images modulo primes, then lifting, without letters |
| Common divisors over $L$ | Modulo primes (Langemyr and McCallum 1989; Encarnación 1995), with a proof by division and by the degree at one prime |
| Linear systems over $K[x]$ | One fraction-free elimination for all right sides |
| Integral basis | Explicit for one root. Round 2 for towers; the local method of van Hoeij (1994) is **not** built |

With letters, functions of multiples are computed over $L$, and a large order is slow. The derivative
of a random elementary function with small coefficients is integrated in 5 ms (median, square root of
degree 3 to 6) to 50 ms (nested roots). With a letter, a third of such cases take more than 2 seconds.

## Comparison with FriCAS

From its source, version as read in 2026-12, under its BSD license: `intalg.spad`,
`intef.spad`, `pfo.spad`, `divisor.spad`, `intaf.spad`, `curve.spad`, `intclos.spad`. Nothing of its code
was copied or translated. The gaps below are about cases it does not finish and about what it
reports, not about wrong integrals.

| Step | FriCAS | Its gaps | Verin |
|---|---|---|---|
| Integral basis | Trager's algorithm; normal at infinity | | The same for any tower; explicit for one root |
| Several roots | Primitive element | Coefficients usually grow | Any order of monomials, no primitive element |
| Hermite reduction | Integral basis; change of variable so that the integrand is integral at infinity | What is not integral at infinity afterwards is returned unevaluated, without saying that this is a proof | `SecondKind` as a proof |
| Residues | Resultant; special cases: rational residues, pairs, even polynomials, pure cubes, and a trace argument that assumes a doubly transitive Galois group | Errors "implementation incomplete" (constant residues, irrational residues, several nonlinear factors, trace zero) | One method: splitting field and a basis over $\mathbb{Z}$, with a limit on the degree |
| Torsion | Orders modulo one or two primes, then the function | No limit on the search for the order; one prime over a number field; a failure does not say whether it is a proof | At least two places in every case, conditions for good reduction checked with a proof, limits, and the evidence in the answer |
| Divisors | Ideals with an integral basis; faster code for hyperelliptic curves | Errors for singular points and some hyperelliptic cases | One representation, no special cases; slower on hyperelliptic curves |
| Parameters | Replaced by random integers for the torsion test | The order found that way is a guess, which the function then confirms; a failure proves nothing | Generic answers with exact conditions; the torsion test at two places is a proof for the letters |
| Mixed case | Logarithmic terms by a heuristic over an algebraic field | Errors "implementation incomplete" otherwise | Not covered; the interface is ready |
| Elliptic integrals | Given for square roots of cubics and quartics | | Real normal forms with their intervals, checked by differentiation |
| Answer | Unevaluated integral, or an error | Three outcomes look alike | `Elementary`, `NotElementary`, or `Incomplete` with the reason |

To match it: the mixed case. Better by design: irrational
residues, proofs kept apart from giving up, and limits. None of this has been measured against
FriCAS yet. The integration files of Hebisch and Blake are good test data for that.

## Comparison with the substitution search in Bela

Bela's `bela-substitution` (after Blake, arXiv:2004.04910) looks for one substitution
$u = N(x)/(M(x)\,y)$ that turns the integrand into a rational function of $u$.

| | Bela's search | This page |
|---|---|---|
| Functions | One root of index 2, 3, or 4; `nested` handles some roots within roots and symbolic exponents | Any tower up to the limit |
| Bounds | $\deg N \le 8$, $M$ from few factors | None on the answer; limits on work |
| Parameters | Yes, in the coefficients | Yes, with conditions |
| Answers | Short, as the substitution is short | Sometimes long |
| Several unrelated logarithms | No: one substitution gives all of them | Yes |
| No answer | Says nothing | A proof, or a reason |

They complement each other. A caller that wants both should search for a substitution first,
for the shorter answer, and use this algorithm for the decision. The search
is not reused here, since none of its steps is one of this algorithm.

## Open choices

1. **The method `"risch"`.** `auto` uses this page's algorithm. Whether `"risch"` should, too.
   Recommendation: yes, since algebraic functions are a part of Risch's problem.
2. **Saying "not elementary" to the user.** The `risch` method already records a proof for
   towers. Recommendation: the same record with the three obstructions above; the texts are
   to be approved.
3. **The crate.** `verin-algebraic-functions` is a new crate in the layer without expressions,
   beside `polynomials`, so that each layer is tested alone. It has its own small `Field` and
   `Polynomial`, as `crates/integration` does; merging the two is a change to code that others
   work on, so it is left for later. The alternative is a module of `integration`.
4. **Limits.** Those of `auto` are measured. The larger ones above are for a caller that wants a
   proof.
5. **Shorter functions.** Whether to spend work on simplifying $u_j$ before returning them.
6. **Letters.** How to say "not elementary" when it holds outside some values, and when it holds
   only for independent letters. Recommendation: the first with its conditions as a guard, the
   second as a remark that names no conclusion for values.
7. **Normal forms.** Proposed for users, correct usage first:

   ```python
   integrate(1/sqrt(1 - x**4), x, elliptic=True)   # proposed
   ```

   Recommendation: `elliptic=False` by default, as the pieces have unrelated constants, and an
   answer with several pieces as a `piecewise` with their conditions.
8. **The limit 24** for residue fields. A general quintic needs 120 and is refused, after factoring
   over a field of degree 20. Recommendation: measure, and lower it if that hurts.

## What has been checked

**Random cases**, with exact comparison of the derivative in every one:

| Integrand | Curves | Integrated, or proved | Not decided |
|---|---|---|---|
| Derivatives of $v + \sum c_i \log u_i$ | one square root | 6,311 | 7: the curve is reducible |
| The same | one root of degree 3 to 5; two; nested; cubic equations | 10,433 | 1,206: reducible; 180: poles of too high degree; 1: stopped after 3 s |
| The same with $c_i$ in quadratic fields, second campaign | one; two; nested | 2,868 | 131: reducible; 262: poles of too high degree; 63: stopped after 3 s |
| Logarithms of functions of order 2 to 10 and 12 | genus 1 | 9,356 | none |
| Derivatives plus a differential without poles | genus 1 and 2 | 5,894 times `FirstKind` | none |
| Random functions, second campaign | all of these | 4,998 proofs that none exists | 1 refused by the second proof; the rest by limits |

Nothing elementary was called not elementary. The one claim refused is true, and its identity holds at
every prime (see [above](#the-second-proof)). The identity of the second proof was also tried on
known derivatives at up to six primes, and always held. With a letter, 319 of 516 random
derivatives were integrated within 3 s. At more than 5,000 values that the conditions allow,
the answers and claims with a letter agreed with those for the value.

**At 50 to 150 digits:** the derivatives of 230 answers at 920 complex points, and 164 pieces of
elliptic normal forms of random square roots at 983 points, also with complex branch points.

**What these found:**

- common divisors with letters, and products of divisors over $\mathbb{Q}$, grew without bound;
- with places of degree 1 alone, the second proof could not refute differentials of the second kind on
  curves such as $y^3 = x^3 + 1$;
- the derivative check did not know the elliptic integrals.

Not confirmed by that check, and so not returned: 15 of 152 elliptic normal forms, 13 of them with a
radicand that has four real roots and is positive only between them.

## References

- M. Bronstein, *Symbolic Integration Tutorial*, ISSAC 1998; *Integration of elementary
  functions*, J. Symbolic Computation 9 (1990).
- B. Carlson, *Elliptic Integrals*, chapter 19 of the NIST Digital Library of Mathematical
  Functions (19.7.8 for the change of the characteristic).
- P. Chebyshev, *Sur l'intégration des différentielles irrationnelles*, J. Math. Pures Appl. 18
  (1853).
- H. Cohen, *A Course in Computational Algebraic Number Theory*, Springer 1993.
- J. H. Davenport, *On the Integration of Algebraic Functions*, LNCS 102, Springer 1981.
- P. Domich, R. Kannan, L. Trotter, *Hermite normal form computation using modulo determinant
  arithmetic*, Math. of Operations Research 12 (1987).
- M. Encarnación, *Computing GCDs of polynomials over algebraic number fields*, J. Symbolic
  Computation 20 (1995).
- D. Ford, *On the computation of the maximal order in a Dedekind domain*, thesis, Ohio State
  1978.
- É. Goursat, *Note sur quelques intégrales pseudo-elliptiques*, Bull. Soc. Math. France 15 (1887).
- A. Grothendieck, *SGA 1*, exposé XIII.
- F. Hess, *Computing Riemann–Roch spaces in algebraic function fields and related topics*,
  J. Symbolic Computation 33 (2002).
- N. Katz, *Galois properties of torsion points on abelian varieties*, Inventiones 62 (1981).
- G. Labahn, M. Mutrie, *Reduction of elliptic integrals to Legendre normal form*, University of
  Waterloo (1997).
- L. Langemyr, S. McCallum, *The computation of polynomial greatest common divisors over an
  algebraic number field*, J. Symbolic Computation 8 (1989).
- D. Masser, U. Zannier, *Torsion anomalous points and families of elliptic curves*, American J. of
  Math. 132 (2010).
- T. Mulders, A. Storjohann, *On lattice reduction for polynomial matrices*, J. Symbolic
  Computation 35 (2003).
- J.-P. Serre, J. Tate, *Good reduction of abelian varieties*, Annals of Math. 88 (1968).
- J. Silverman, *Heights and the specialization map for families of abelian varieties*, J. reine
  angew. Math. 342 (1983); *The Arithmetic of Elliptic Curves*, 2nd edition, Springer 2009.
- B. Trager, *Algebraic factoring and rational function integration*, SYMSAC 1976;
  *Integration of Algebraic Functions*, thesis, MIT 1984.
- M. van Hoeij, *An algorithm for computing an integral basis in an algebraic function field*,
  J. Symbolic Computation 18 (1994).
- P. Wang, *A p-adic algorithm for univariate partial fractions*, SYMSAC 1981.
