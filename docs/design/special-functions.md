# Special functions

Names and signatures approved for the SymRs native API on 2026-12-09 to 2026-12-11 carry
over to Verin unchanged, except where noted. Renamed 2026-12-19 for clarity: `erf`, `erfc`,
`erfi`, `Ei`, `Si`, `Ci`, `Shi`, `Chi`, and `li` become full words (below); function
names are lowercase, and only types are capitalized.

## Where they live

Elementary and everyday functions stay at the top level (trigonometric and hyperbolic
functions and their inverses, `exp`, `log`, `sqrt`, `root`, `phase`, `heaviside`,
`dirac_delta`, `kronecker_delta`, `maximum`, `minimum`, `gcd`, `haversine`, `versine`,
`gudermannian`, `sinc`). Everything else is in `verin.special`, the rule of
`scipy.special`. No name shadows a Python built-in; a test pins the list.

## Names

| Family | Names |
|---|---|
| Error functions | `error_function(z)`, `complementary_error_function(z)`, `imaginary_error_function(z)` (renamed 2026-12-19 from `erf`, `erfc`, `erfi`) |
| Exponential and logarithmic integrals | `exponential_integral(z)` (Ei), `generalized_exponential_integral(z, order=n)` (Eₙ, DLMF's name), `logarithmic_integral(z)` (li) (renamed 2026-12-19 from `Ei`, `li`) |
| Sine and cosine integrals | `sine_integral(z)`, `cosine_integral(z)`, `hyperbolic_sine_integral(z)`, `hyperbolic_cosine_integral(z)` (renamed 2026-12-19 from `Si`, `Ci`, `Shi`, `Chi`) |
| Fresnel integrals | `fresnel_sine(z)`, `fresnel_cosine(z)`, with sin(πt²/2) and cos(πt²/2) (SymPy, SciPy, Mathematica, and DLMF agree) |
| Gamma family | `gamma_function`, `log_gamma`, `gamma_lower(x, s=a)`, `gamma_upper(x, s=a)`, `polygamma(x, order=n)`; the base function is the family prefix |
| Beta family | `beta_function(a, b)`, `beta_incomplete(x, alpha=, beta=)` (B_x(α, β)), `beta_incomplete_regularized(x, alpha=, beta=)` (I_x(α, β)) |
| Zeta and polylogarithm | `zeta_function(s)` (Riemann), `zeta_function(s, a=)` (Hurwitz), `polylog(z, order=s)`, `lerch_transcendent(z, s=, a=)` |
| Hypergeometric | `hypergeometric(z, upper=[...], lower=[...])` (both required), `appell_f1(x, y, upper=a, upper_per_variable=(b1, b2), lower=c)`, `meijer_g(z, upper=(a_first, a_rest), lower=(b_first, b_rest))` |
| Elliptic integrals | `elliptic_integral_first_kind(parameter=m)` is K(m), `elliptic_integral_first_kind(phi, parameter=m)` is F(φ\|m); `elliptic_integral_second_kind` likewise; `elliptic_integral_third_kind(characteristic=n, parameter=m)` is Π(n\|m), with `phi` Π(n; φ\|m) |
| Jacobi elliptic functions | `jacobi_sn`, `jacobi_cn`, `jacobi_dn`, `jacobi_amplitude`, each `(x, parameter=m)` or `modulus=k`; ratio functions are quotients, not names |
| Bessel family | `bessel_first_kind`, `bessel_second_kind`, `modified_bessel_first_kind`, `modified_bessel_second_kind`, `hankel_first_kind`, `hankel_second_kind`, `spherical_bessel_first_kind`, `spherical_bessel_second_kind`, all `(x, order=n)`, `order=` required; `airy_ai`, `airy_bi` |
| Orthogonal polynomials | `chebyshev_first_kind(x, degree=n)`, `chebyshev_second_kind`, `hermite_physicists(x, degree=n)` (H₂ = 4x² − 2), `hermite_probabilists(x, degree=n)` (He₂ = x² − 1), no bare `hermite`; `legendre(x, degree=n)`; `associated_legendre(x, degree=l, order=m, condon_shortley_phase=)` (keyword required); `laguerre(x, degree=n, alpha=0)`; `gegenbauer(x, degree=n, alpha=a)`; `jacobi_polynomial(x, degree=n, alpha=a, beta=b)`; `spherical_harmonic(degree=l, order=m, polar=, azimuth=)` (Condon–Shortley phase included); `bernoulli_polynomial(x, degree=n)` |
| Other | `lambert_w(z, branch=0)` (see [elementary function rules](elementary-function-rules.md)), `marcum_q(b, order=m, noncentrality=a)`, `mathieu_c(x, characteristic=a, q=q)`, `mathieu_s` |

## Signature rules

- The main variable is positional; orders, degrees, and other parameters are keyword-only,
  with shared names (`order=`, `degree=`, `parameter=`, `upper=`, `lower=`). Keywords are
  descriptive where the parameter has a recognized name, a letter only where the letter
  is its only name in every reference.
- Exceptions where notation fixes the order: `binomial(n, k)`, `beta_function(a, b)`,
  `gcd`, `lcm`, `root(x, n)`, `rising_factorial(x, n)`, `falling_factorial(x, n)`.
- Elliptic integrals and Jacobi elliptic functions require `parameter=` (m) or
  `modulus=` (k, m = k²): software uses m, references such as DLMF use k, and a bare
  argument would give plausible wrong values.
- Convention traps take a required keyword: `bernoulli(n, convention=)` (`"minus"`,
  B₁ = −1/2, or `"plus"`), `associated_legendre(..., condon_shortley_phase=)`.
  Strings are exact, with suggestions on a mismatch (design principle 8, 2026-12-12;
  supersedes the 12-10 case-insensitive synonym lists).

## Build order (2026-12-19)

In waves, each function with its branch cuts, derivative rules, certified numeric
evaluation, and Lean coverage before any integration rule may return it: error functions
(entire, no cuts); exponential, logarithmic, sine, cosine, and hyperbolic sine and cosine
integrals; Fresnel integrals; incomplete gamma functions; `polylog`; elliptic integrals; `hypergeometric` and `appell_f1`. Meijer G
and the orthogonal polynomials later. Lean's totalized values at poles are never imported
as mathematical values. Branch contracts per family are recorded with each wave.

## Error functions: branch and evaluation contract

All three are entire on the complex plane and real on the real axis. The error and
imaginary error functions are the primitives of $2\exp(-z^2)/\sqrt{\pi}$ and
$2\exp(z^2)/\sqrt{\pi}$, respectively, with value zero at zero. The complementary
error function is one minus the error function, so its derivative has the opposite
sign and its value at zero is one. Their chain rules have no additional branch
conditions; any conditions on the argument itself still apply.

Numeric evaluation encloses both components with ball arithmetic and bounds the
omitted Taylor terms. For the complementary function on the positive real tail,
integration by parts gives a separate remainder bound after factoring out
$\exp(-x^2)/(x\sqrt{\pi})$; this can resolve a tiny positive value without
subtracting two approximations near one. Where neither enclosure method can
reach the requested accuracy within its limits, numeric evaluation reports
`PrecisionNotReached`. The Lean rules formalize the primitive normalization and
chain rules. Integrators do not yet produce these functions.

For large complex arguments, use the horizontal integral of the Gaussian
after extracting $e^{-z^2}$. Repeated integration by parts against
$e^{-2zt}$ gives the asymptotic coefficients and an integral remainder.
If $\Re z\ge -1$, Cauchy's estimate on the unit circle about each real
$t\ge 0$ bounds the absolute integral of the $N$th derivative, weighted
by $|e^{-2zt}|$, by $4096N!$ (or $64N!$ when $\Re z\ge0$). After
extracting $e^{-z^2}/(z\sqrt{\pi})$ the error is thus bounded by
$4096N!/(2|z|)^{N-1}$. The evaluator uses only truncations with an
adequate proved remainder, including near the imaginary axis. It uses
reflection and the rotation $\operatorname{erf}(iz)=i\operatorname{erfi}(z)$
to cover the other directions. Precision and ambiguous input boxes can
still exhaust the available methods.

A finite Taylor germ integrates the Gaussian chain rule term by term
with its value at the center as the constant. On the real rays, erf tends
to $\pm1$, erfc tends to $0$ at $+\infty$ and $2$ at $-\infty$, and
erfi tends to $\pm\infty$. Oddness, complementary reflection, and the
imaginary-argument connections apply exactly to finite complex scalars.

## Exponential and logarithmic integrals: branch contract

Use the real and complex conventions of the OSR heads `ExpIntegralEi`,
`ExpIntegralE`, and `LogIntegral`. In Verin the argument is first, and
`generalized_exponential_integral(z, order=n)` requires `order=` even for
integer orders. These are separate functions; the generalized function
with order one is not `exponential_integral(z)`.

| Function | Complex analytic domain | Real convention |
|---|---|---|
| `exponential_integral(z)` | Off $(-\infty,0]$, use $\gamma+\operatorname{Log}z+\sum_{k\ge1}z^k/(k\,k!)$, with the principal logarithm and Euler's constant $\gamma$. | At nonzero real $x$, use the principal value, replacing $\operatorname{Log}x$ in this formula by $\log|x|$. On the negative axis the real value is the mean of the two complex boundary values, which differ from it by $+i\pi$ above and $-i\pi$ below. |
| `logarithmic_integral(z)` | Off $(-\infty,1]$, compose the complex exponential integral with the principal logarithm. | For $x>0$, $x\ne1$, use the real exponential integral of $\log x$. On $0<x<1$ the exact real input takes the principal value, not either complex boundary value. The continuous real endpoint at zero is zero. |
| `generalized_exponential_integral(z, order=n)` | Off $(-\infty,0]$, use $z^{n-1}\Gamma(1-n,z)$ with principal power and upper incomplete gamma. For $n=0,-1,-2,\ldots$ this continues across the cut at every $z\ne0$. | For real $n$, the real branch is defined for $x>0$ and also for $x<0$ at nonpositive integer orders. Do not assign real values on the cut at other orders. |

`exponential_integral(0)` and `logarithmic_integral(1)` are logarithmic
singularities, not finite values. The continuous real-endpoint value
$\operatorname{li}(0)=0$ and the generalized value $E_n(0)=1/(n-1)$
for $\Re n>1$ extend the domains stated by the OSR heads. They require
their own argument or proof; Lean's totalized values outside those domains
are not evidence. At nonpositive integer order $n=-k$,
$E_{-k}(z)=e^{-z}\sum_{j=0}^{k} k!/[ (k-j)! z^{j+1}]$ for $z\ne0$;
in particular $E_0(z)=e^{-z}/z$.

With a fixed order, the derivatives with respect to the argument are
$e^z/z$, $1/\operatorname{Log}z$, and $-E_{n-1}(z)$, respectively. Apply
the chain rule on the domain of the corresponding real or complex
derivative. In particular, the real derivative on a principal-value
segment does not certify a complex derivative there. On the common slit
plane, the order derivative is $\log(z)E_n(z)-z^{n-1}\partial_a\Gamma(a,z)$
at $a=1-n$. It retains the upper gamma shape partial at removable shape
singularities instead of evaluating the two poles of the complement
formula. Integer orders that remove the cut in the value do not remove
it for this order derivative.

At a fixed noninteger rational order, the right-hand origin germ uses
$\Gamma(1-n)z^{n-1}-\sum_{k\ge0}(-z)^k/(k!(k+1-n))$. The singular
power keeps its principal branch; the second term is an ordinary convergent
series. Positive integer orders instead keep the logarithmic terms.

The real value at zero follows from the negative Ei tail, not from a
value of the logarithm at zero. For $0<x\le e^{-1}$ put $T=-\log x\ge1$.
Then $|\operatorname{li}(x)|=\int_T^\infty e^{-t}/t\,dt\le e^{-T}/T\le x$,
so the continuous real endpoint is zero. This extension supplies a value,
not a complex derivative at zero.

For the exponential integral, bound the tail of the entire series in
its definition separately from the logarithm. On the negative real ray,
$\operatorname{Ei}(-x)=-\Gamma(0,x)$ for $x>0$. On the positive real
ray, split $e^{-x}\operatorname{Ei}(x)$ at $x/2$, expand the resulting
$1/(x-u)$ kernel on $0\le u\le x/2$, and bound the geometric remainder
and the omitted exponential tails separately before multiplying by $e^x$.
For the logarithmic integral, propagate the enclosure through the
composition only after establishing the branch. The generalized function
shares the upper incomplete gamma continuation; the integral on
$[1,\infty)$ with integrand
$t^{-n}e^{-zt}$ also gives the same branch for $\Re z>0$. Evaluate a
real-axis value by its real convention, not by projecting an enclosure
that straddles a discontinuity. If branch membership or the requested
accuracy cannot be certified, decline rather than return an unchecked
approximation. Integrators must not return any of these functions.

## Sine and cosine integrals: branch contract

The sine integrals `sine_integral` and `hyperbolic_sine_integral` normalize
entire primitives of $\sin z/z$ and $\sinh z/z$ to zero at the origin.
Their integrands have the removable value one there. The derivatives use
that value, not a branch guard or a quotient by zero.

`cosine_integral` and `hyperbolic_cosine_integral` use Euler's constant,
the principal logarithm, and the primitive of $(\cos z-1)/z$ or
$(\cosh z-1)/z$ anchored at zero. The analytic domain is the slit plane.
On the negative real axis the value is the upper boundary value (the
corresponding positive-axis value plus $i\pi$), not the real principal
value used by Ei. The derivative along a real path therefore holds on
both nonzero rays; the complex derivative is off the cut only. Both
functions have a logarithmic singularity at zero. Local enclosures use
Taylor majorants. Real tails of Si and Ci use integration by parts on
$\int_x^\infty e^{it}/t\,dt$, and those of Shi and Chi use the difference
and sum of the two real Ei tails, divided by two. On the negative ray
Ci and Chi retain the $i\pi$ boundary term. Boxes meeting the cut that
are not confined to the real axis fail closed.

## Generalized exponential integral evaluation

Evaluate the upper integral in $z^{n-1}\Gamma(1-n,z)$ by integrating the
Taylor expansion of $w^{-n}e^{-w}$ on short horizontal segments, with a
Cauchy bound on omitted coefficients and a separate bound on the remote
exponential tail. At nonpositive integer orders the incomplete gamma factor
has a positive integer shape, so an exponential times a finite polynomial
and an integer power avoid the cut without computing a logarithm. At
small positive real arguments, positive integer orders can instead start
from $E_1(z)=-\operatorname{Ei}(-z)$ and use
$k E_{k+1}(z)=e^{-z}-zE_k(z)$, with all arithmetic rounded outward. Exact
zero is handled by the convergent integral $\int_1^\infty t^{-n}\,dt$ when
$\Re(n)>1$. This endpoint is separate from the slit-plane derivative.

## Fresnel integrals: normalization and enclosures

`fresnel_sine` and `fresnel_cosine` are the entire primitives of
$\sin(\pi z^2/2)$ and $\cos(\pi z^2/2)$ with zero at zero. They have no
branch guards. Substitution $t=u z$ in the defining segment integral
makes each Taylor term of the sine or cosine of $v=\pi z^2/2$ pick up a
factor $z/(2k+1)$, with $k$ the power of $v$. The local enclosures bound the omitted terms by an exponential-series
majorant. On a large real ray, substitute $v=\pi t^2/2$ in the
oscillatory tail and integrate by parts. After truncation, one further
integration by parts bounds the remainder by twice the absolute weight
at the lower endpoint. An enclosure declines when neither bound can
settle the requested precision within the work limit.

## Incomplete gamma: shape and argument domains

`gamma_upper(x, s=a)` and `gamma_lower(x, s=a)` use the same principal power.
For the upper function integrate $w^{a-1}e^{-w}$ from $x$ to infinity along
a horizontal ray, off the nonpositive real axis. Equivalently, subtract the
segment integral from $1$ to $x$ from the real tail integral starting at $1$:
truncate both contours and close them with a vertical segment at the far end,
whose integral tends to zero. The lower function is $\Gamma(a)-\Gamma(a,x)$;
its continuation has poles at nonpositive integer shapes. Positive integer
shape makes both argument functions entire, including on the negative axis.

With the shape fixed, the argument derivatives are $-x^{a-1}e^{-x}$ (upper)
and $x^{a-1}e^{-x}$ (lower). The chain rule retains the argument-domain and
shape-pole guards. When both arguments vary, add the two partials with
their corresponding chain-rule factors. At fixed $x$ off the slit and away from the lower shape poles, the lower
shape derivative is
$\gamma(a,x)\operatorname{Log}x - x^a\,{}_2F_2(a,a;a+1,a+1;-x)/a^2$.
It follows by locally uniform differentiation of the lower series:
$(a)_k/(a+1)_k=a/(a+k)$. Subtract this derivative from
$\Gamma(a)\psi(a)$ for the upper shape derivative. At exact nonpositive
integer shapes in the local chart, the upper partial instead matches
Laurent coefficients of the complete gamma and the lower series. The
residues cancel before evaluation; the coefficient of degree one is
finite, including the contribution from the square of the principal
logarithm. The convergent local chart accepts an argument norm bound of
32, with extra working precision to handle cancellation. Boxes not certified to be at the removable shape need not
be enclosed by this route. The integer-shape removal of the argument
cut does not extend to a shape neighborhood.

For positive integer upper shape, an exponential times a finite polynomial
avoids continuation across the cut. Otherwise the upper enclosure integrates
Taylor coefficients on certified short segments and bounds the remote tail
by a decaying exponential times a power. Far enough to the right, take
finitely many steps of integration by parts instead. After extracting
$e^{-x}x^{a-1}$, the error is the magnitude of the first omitted factor
times a bound on the normalized residual integral. For $t\ge0$,
$|1+t/x|\ge1$ and $\log|1+t/x|\le t/\Re x$ when $\Re x>0$.
With $\Re(a-1)\le\Re x/2$, the integral is bounded by
$2e^{\pi|\Im a|/2}$. Only use this route when the resulting error bound
meets the working target. For exact shapes from $-64$ through zero in
the right tail, differentiate that same finite sum and its remainder.
The normalized residual integral has magnitude at most one: $\Re(a)-1$
is negative and $|1+t/x|\ge1$. Its shape derivative adds
$\operatorname{Log}(1+t/x)$, of magnitude at most $t/\Re x+\pi/2$;
the integrated bound is less than two for $\Re x\ge32$. Include both
this residual and the derivative of the common leading power when
certifying the shape partial. This avoids subtracting individually
singular complete and lower shape partials. On the same right tail, the
lower enclosure can
subtract the upper enclosure from complete gamma. Elsewhere the lower
enclosure uses the convergent series $x^a\sum_{k\ge0}(-x)^k/[k!(a+k)]$ and a geometric tail
majorant, retaining the meromorphic dependence on shape. At zero and
$\Re(a)>0$ the lower endpoint is zero; the upper endpoint is the complete
gamma integral, the sum of the lower and upper integrals at one. If the
positive-real-part condition is known, construction uses these exact
endpoint values. For a positive integer shape the upper value is the
corresponding factorial, and local series use the finite exponential
polynomial for the upper function and its complement for the lower one.
For rational nonintegral shape and a one-sided approach through positive
arguments, the same convergent lower series gives a Puiseux expansion; the
upper expansion subtracts it from the complete value. For nonpositive
integer upper shapes, $\Gamma(n,x)=x^n E_{1-n}(x)$ gives the logarithmic
and polar terms as $x$ approaches zero through positive reals; it does
not supply a lower-gamma value at a shape pole.
At a positive rational argument center $c$ and fixed rational shape, the
signed argument derivative fixes the regular germ. Write it as
$f(c)\sum b_k w^k$ with $w=x-c$ and $b_0=1$. The differential equation
$(c+w)f'=(a-1-c-w)f$ gives
$c(k+1)b_{k+1}=(a-1-c-k)b_k-b_{k-1}$, with $b_{-1}=0$.
The degree-$k+1$ coefficient is $f(c)b_k/(k+1)$ and the constant is
the corresponding incomplete gamma value. This also applies to the upper
function at a nonpositive integer shape, without using the meromorphic
lower value there.
Along the positive real tail, the upper value tends to zero for any fixed
finite shape. The lower value tends to complete gamma when the shape is
not a pole. At finite points, substitution gives the limit jointly in
shape and argument off the argument slit (and away from lower shape
poles); a fixed positive integer shape is continuous even across the
argument slit. Other endpoints or a box whose
branch, shape pole, or accuracy cannot be resolved may be declined rather
than assigned a value by totalization. The generalized exponential integral
uses the same upper enclosure and a principal power, with the convergent
endpoint value at zero when $\Re(n)>1$.

## Complete gamma and logarithmic gamma

`gamma_function(z)` is the meromorphic continuation of the complete gamma
integral. It has poles at the nonpositive integers and no branch cut. In
particular, real values between its negative-axis poles need not be positive.

The exact constructor recognizes positive integers and positive and
negative half-integers, using $\Gamma(1/2)=\sqrt{\pi}$ and
$\Gamma(z+1)=z\Gamma(z)$. It rejects exact poles. The recurrence and
reflection are identities on their regular domains, not ways of assigning
values at a pole. For large negative real part, numerical reflection uses
$\Gamma(z)=\pi/[\sin(\pi z)\Gamma(1-z)]$ only when the denominator
can be certified nonzero. `log_gamma(1)` and `log_gamma(2)` are exactly
zero.

`log_gamma(z)` is the analytic logarithm of gamma on the plane slit along
$(-\infty,0]$, normalized to zero at one. It agrees with the real logarithm
of gamma on the positive real axis. This matches OSR's `LogGamma` and is
not the composition of the principal logarithm with `gamma_function`.
Neither the cut nor a pole is assigned a finite value by totalization.

Writing $\psi$ for digamma (polygamma of order zero), the derivatives
with respect to the argument are $\Gamma(z)\psi(z)$ and $\psi(z)$,
respectively, on the same domains. The chain rules preserve those domains.

For certified evaluation, shift to the right half-plane and use the
Euler–Maclaurin expansion of the logarithmic gamma function with the
periodic Bernoulli remainder bound. Shift back by subtracting principal
logarithms for `log_gamma`; for `gamma_function`, exponentiate first and
shift back by dividing by the product of the intervening arguments, so
negative real nonintegers are handled without crossing a logarithmic cut.
Far inside the right half-plane, use the exact lower bound on the real part
in the periodic Bernoulli remainder bound to take fewer terms without losing
accuracy.
Far to the left, retain the analytic logarithm by reflecting through
$1-z$. In the upper half-plane use
$\log(2\pi)-i\pi/2+i\pi z-\operatorname{Log}(1-e^{2i\pi z})-\log\Gamma(1-z)$;
use conjugation in the lower half-plane. The principal logarithm here
acts on a factor with positive real part, not on gamma or sine itself.
The expression agrees with the reflection identity on the positive
interval $(0,1)$ in the upper boundary limit, fixing its branch.

At supported rational centers, Taylor coefficients of `log_gamma` come from
polygamma, and exponentiating the nonconstant part of that jet gives the
`gamma_function` jet after multiplication by its value at the center. At a
gamma pole, shift to a regular center and divide by the finite product from
the recurrence to obtain a Laurent expansion on the punctured neighborhood.
At zero approached from the positive ray,
$\log\Gamma(z)=\log\Gamma(1+z)-\log z$ gives the logarithmic expansion.
This does not assign a value at zero or define an expansion across the cut.
At a nonpositive rational center, a one-sided path whose leading displacement
has nonzero imaginary part fixes the lateral chart. Shift to a positive
center by the same recurrence: for each factor with negative real center
use $\operatorname{Log}w=\operatorname{Log}(-w)\pm i\pi$ with the certified
side. At a pole, keep the logarithm of the vanishing factor as well. In
particular, for $z=-1+it$ and $t\to0^+$ the constant including the log term
is $-\log t-3i\pi/2$, not a phase wrapped into the principal range. A
path on the removed negative real axis is not assigned a boundary value.

`polygamma(x, order=n)` requires a nonnegative integer order (zero is
digamma). It is meromorphic, with poles at the nonpositive integers and
no logarithmic cut. The argument derivative raises the order by one;
a varying order is not differentiated. Its enclosure differentiates the
Euler–Maclaurin expansion and its integral remainder in the shifted
right half-plane, then uses the differentiated recurrence to shift back.
Far to the left, it differentiates digamma's reflection identity:
$\psi^{(n)}(z)=(-1)^n\psi^{(n)}(1-z)-\pi^{n+1}P_n(\cot(\pi z))$,
where $P_0(t)=t$ and $P_{n+1}(t)=-(1+t^2)P_n'(t)$. The cotangent
quotient is used only when the sine enclosure excludes zero.
The numeric evaluator currently caps the order at 64 and fails closed
when it cannot enclose the requested result. For fixed order the
symbolic series uses higher orders as Taylor coefficients and the
differentiated recurrence for Laurent terms at supported poles.
At bounded integer and half-integer points, digamma shifts to its value
at one (using $\psi(1/2)=\psi(1)-2\log 2$ for the half-integers). For
positive integer $m$ and positive order $n$, the exact reduction is
$(-1)^{n+1}n!\,[\zeta(n+1)-\sum_{k=1}^{m-1} k^{-n-1}]$; bounded
orders and shifts use it without computing an enclosure.

## Beta functions: principal branches and parameter poles

`beta_function(a, b)` is the meromorphic quotient
$\Gamma(a)\Gamma(b)/\Gamma(a+b)$. It has no branch cut. A nonpositive
integer in either numerator parameter is a pole when the denominator
is regular. At intersections of singular hyperplanes the evaluator
must not assign a value by dividing totalized gamma values or silently
choosing a one-parameter restriction. If only $a+b$ is a nonpositive
integer, the reciprocal gamma factor vanishes, so the value is zero.
On the regular domain with all three gamma factors finite, the two
parameter derivatives are $B(a,b)(\psi(a)-\psi(a+b))$ and
$B(a,b)(\psi(b)-\psi(a+b))$, where $\psi$ is digamma. In a
one-variable series the parameter path is explicit. When the three gamma
germs are available, their quotient is taken as a Laurent or Puiseux
series; pole cancellation along this path does not define the value at
a singular intersection.

`beta_incomplete(x, alpha=a, beta=b)` is the principal continuation of
$\int_0^x t^{a-1}(1-t)^{b-1}\,dt$ from $0<x<1$, initially with
$\operatorname{Re}(a)>0$. Its principal powers give cuts
$(-\infty,0]$ and $[1,\infty)$, with the convergent endpoint values
$B_0(a,b)=0$ for $\operatorname{Re}(a)>0$, and $B_1(a,b)=B(a,b)$ when
both real parts are positive. Special parameters can remove a cut. The
continuation in $a$ has possible poles at nonpositive integers (a
vanishing series coefficient can remove a pole). Away from the cuts
and parameter poles its $x$ derivative is $x^{a-1}(1-x)^{b-1}$.
The guarded derivative rules cover positive real shapes and $0<x<1$.
The first shape derivative differentiates the locally uniformly convergent
Gauss series, producing a factor of $\log x$ and squaring the term's
$a+k$ denominator. The second shape derivative uses
$B_x(a,b)=B(a,b)-B_{1-x}(b,a)$. The regularized derivatives also
differentiate the normalization $B(a,b)$.

`beta_incomplete_regularized(x, alpha=a, beta=b)` has the same principal
convention and divides by $B(a,b)$, both for the function and its $x$
derivative. At singular parameter values the quotient can have
cancellations; the evaluator must certify the continuation or decline,
not divide by zero. On positive real parameters it takes the endpoint
values 0 and 1. The certified incomplete evaluator works first on
positive real shapes and $0\le x\le1$, with bounded series near zero
and the complementary identity near one. For complex boxes off both
cuts, it also uses the Gauss series in a certified disk about zero or
its reflection about one. The first chart requires $\Re a>0$; the
reflected and regularized charts also require $\Re b>0$. Unsupported
inputs and uncertain poles fail closed. Symbolic calls preserve the
full arguments except at exact specializations.

## Zeta and polylogarithm: principal branches

`zeta_function(s)` is the meromorphic continuation of the Riemann zeta
series, with a simple pole at one and no cut in `s`. `zeta_function(s, a=a)`
is the Hurwitz continuation in `s` of the series of principal powers
$(n+a)^{-s}$, $n=0,1,\ldots$, on $\Re a>0$, the branch supported by OSR.
At `a=1` the definitions agree. For exact integers $-63\le s\le0$,
a certified right-half-plane shift normalizes to $-B_{1-s}(a)/(1-s)$,
the terminating Euler–Maclaurin value. This polynomial is not a domain
extension in the shift. The closed left half-plane is not assigned
Hurwitz values by this contract. The fixed-`s` partial derivative in `a` is
$-s\,\zeta(s+1,a)$ for $s\ne0,1$, and $-1$ at zero, since
$\zeta(0,a)=1/2-a$. In particular, multiplying zero by a call at the pole
would not implement that derivative. The `s` derivative differentiates the
meromorphic continuation (equivalently differentiates the Dirichlet
series on $\Re s>1$), and keeps the pole guard.

Far to the left, the Riemann specialization can use the functional equation
with the gamma and zeta factors at $1-s$ in the right half-plane. The
trigonometric factor is multiplied, not inverted. The differentiated
reflection uses the product rule without dividing by any factor; at
negative even orders only the differentiated trigonometric factor
survives. A Dirichlet bound on the right-half-plane derivative tail can
be used as an absolute error in the reflected expression. Exact negative
even zeros and bounded integer Bernoulli values normalize before enclosure.
The order series at zero has constant $-1/2$ and linear coefficient
$-\log(2\pi)/2$. The first two Laurent terms at one are
$(s-1)^{-1}-\psi(1)$. The limit along the positive real ray is one. At
fixed positive real Hurwitz shift $a$, the linear coefficient at order
zero is $\log\Gamma(a)-\log(2\pi)/2$, which reduces to $-\log(2)/2$ at
$a=1/2$. The Laurent constant at
one is $-\psi(a)$, with residue one as in the Riemann specialization.
At fixed rational order $s\ne1$, expand a varying shift about a positive
rational center using coefficients $(-1)^k(s)_k\zeta(s+k,a)/k!$.
When $s+k=1$ and $k>0$, the zero of the rising factorial cancels the
pole and the coefficient is $-1/k$. At a one-sided approach to zero
through positive shifts, first separate $a^{-s}$ using the shift identity
$\zeta(s,a)=a^{-s}+\zeta(s,a+1)$. The germ does not assign a value on the
excluded boundary.

`polylog(z, order=s)` continues $\sum_{n\ge1}z^n n^{-s}$ from the unit disk
on the complex plane slit along $[1,\infty)$, with value zero at zero.
At $z=1$ the convergent endpoint equals $\zeta(s)$ for $\Re s>1$;
this extension does not certify a derivative on the cut. For fixed order,
its derivative in `z` is $\operatorname{Li}_{s-1}(z)/z$, with the removable
value one at zero. The fixed-order rule never drops a varying order.
For fixed rational order, the identity $\operatorname{Li}_s(z)=z\Phi(z,s,1)$
shares the Lerch Taylor jet at nonzero rational centers inside the disk.
It also gives a left-hand germ at one from the Lerch Mellin expansion,
including fractional powers for nonintegral order. This does not make
both lateral values on the cut equal.
At fixed positive real order $s$, $\operatorname{Li}_s(-r)$ tends to
$-\infty$ as $r$ tends to positive infinity. In the Mellin integral
for its negative, the factor $r/(e^t+r)$ is at least $1/2$ on
$0\le t\le\log r$, giving the lower bound
$(\log r)^s/(2\Gamma(s+1))$.

Hurwitz evaluation uses a finite sum followed by an Euler–Maclaurin
correction with a periodic Bernoulli remainder bound, uniform on a
certified box. On the Euler–Maclaurin chart the first order partial
can differentiate the finite terms and bound the differentiated remainder
by Cauchy's estimate on a radius-$1/4$ order disk about each input point.
This estimate is applied to the analytic remainder, not to the zeta pole.
The differentiated integral term retains the pole and rejects boxes on
which its denominator cannot be separated from zero.
Polylogarithm's defining series is enclosed by bounding the
ratio of absolute terms uniformly beyond a chosen index. Its order
partial is enclosed on the same open disk by multiplying each summand
by $-\log n$. The first term vanishes, and for $n\ge2$ the factor
$\log(n+1)/\log n\le \exp(2/n)$ is included in the ratio bound. The
exact orders zero and one also have elementary value enclosures off the
cut; at the endpoint one use the zeta enclosure for the value. For exact
integer orders 3 through 16, inversion outside the unit disk uses
principal $\log(-z)$ off the positive-real cut and the reciprocal series,
with sign set by the order's parity. The centered Bernoulli polynomial
in this identity has real coefficients in $\log(-z)$. If the reciprocal
series cannot be enclosed, inversion certifies no value. For positive
real order, a left-hand chart also uses Euler's change of variable
$u=z/(z-1)$. In $-\sum_{k\ge1}u^k\Delta^{k-1}f(1)$, where
$f(j)=j^{-s}$ and $\Delta f(j)=f(j)-f(j+1)$, the coefficients lie in
$[0,1]$: the Mellin integral for the finite difference inserts
$(1-e^{-t})^{k-1}$ into the normalized positive integral for $f(1)$.
The transformed series agrees with the defining series near zero and
continues it on $|u|<1$. The numerical route bounds the omitted geometric
series and uses extra working bits for cancellation in the finite
differences. On the same positive real order chart, differencing
$f'(j)=-\log(j)j^{-s}$ (the derivative in $s$) gives the order partial.
Differentiation of each normalized Mellin moment inserts
$\log t-\psi(s)$. Its absolute expectation is bounded by
$\sqrt{\psi^{(1)}(s)}$ by Cauchy–Schwarz; the decreasing summands of
trigamma give $\psi^{(1)}(s)\le s^{-2}+s^{-1}$. Thus $1+1/s$ bounds
every differentiated coefficient and multiplies the geometric tail.
Each evaluator declines if branch membership or requested precision
cannot be proved.

## Elliptic integrals: parameter, amplitude and principal branches

A call takes exactly one of `parameter=m` or `modulus=k`; the latter
constructs the parameter $m=k^2$. With no amplitude, the first/second
kind uses the integral to $\pi/2$. With an amplitude it uses the incomplete
integral, normalized to zero at zero. No bare argument is interpreted as
a parameter. At $m=0$ both complete values are exactly $\pi/2$ and
both incomplete values are the amplitude on the real no-cut domain.
At the real endpoint $m=1$, the complete first kind diverges and the
complete second kind is exactly one.

On the central strip $|\Re\phi|<\pi/2$, the principal incomplete functions
are defined using the straight path to $w=\sin\phi$ with integrands
$(1-mw^2)^{\mp 1/2}(1-w^2)^{-1/2}$ (first kind, then second). The base
$1-m\sin^2\phi$ must be off the nonpositive-real slit. The complex roots
are principal; canceling the second root against $\cos\phi$ is valid on
this strip, not on all amplitudes. On the real no-cut domain these are the
usual oriented integrals from zero to $\phi$ of
$(1-m\sin^2\theta)^{\mp 1/2}$. Certified enclosures restrict the
binomial-series paths to boxes strictly inside their convergence disks;
an unsupported box is not assigned a value. For the two real moment
factors in the first and second kinds, the logarithmic derivative of
the product yields a two-term coefficient recurrence, avoiding repeated
convolution. When both base magnitudes are at most $q\le1/2$, the
majorant $(j+1)q^j$ decreases by a ratio at most $3/4$ after degree one;
this bounds the entire omitted tail, not just the last term.
For complete real values with $m\le -1$, reversing the sine moment factors
out $1-m$ and evaluates at $m/(m-1)$. For complete complex $K$ and $E$
off $[1,\infty)$, the arithmetic–geometric iteration starts with
$1,\sqrt{1-m}$ in the right half-plane and keeps both iterates there.
Once their half-difference is small relative to a positive lower bound
on their real parts, its quadratic recurrence bounds the remaining
changes to the mean and the remaining weighted squares in $E$. Neither
bound crosses the parameter slit. The complete parameter derivative
rules use the disk $|m|<1$; the quotient formulas have removable values
$\pi/8$ and $-\pi/8$ at zero. The incomplete rules differentiate the
amplitude on the central strip. On the regular moment chart the first
and second kinds also differentiate the parameter, retaining both
contributions when amplitude and parameter vary together. For $m\ne0,1$
the partials are
$[E-(1-m)F-m\sin\phi\cos\phi/\sqrt{1-m\sin^2\phi}]/[2m(1-m)]$
and $(E-F)/(2m)$, respectively. At zero they are
$\pm(\phi-\sin\phi\cos\phi)/4$. The first-kind partial at one is
$[\sin\phi/(1-\sin^2\phi)-F(\phi\mid1)]/4$ on this same chart.

For the third kind the required `characteristic=n` adds the factor
$(1-nw^2)^{-1}$ to the first-kind integrand, so a zero characteristic
reduces exactly to the first kind. The incomplete branch also
requires $1-n\sin^2\phi$ off the nonpositive-real slit: otherwise the
straight path meets a pole. For the complete branch the corresponding
characteristic cut is $n\in[1,\infty)$, distinct from the parameter cut.
The fixed-characteristic, fixed-parameter amplitude derivative is the
reciprocal of $(1-n\sin^2\phi)\sqrt{1-m\sin^2\phi}$. On the complete
and incomplete moment charts, the characteristic and parameter partials
multiply the original integrand by $\sin^2\theta/(1-n\sin^2\theta)$ and
$\sin^2\theta/[2(1-m\sin^2\theta)]$, respectively. The resulting extra
sine square shifts the moments by one, and a geometric-series majorant
with the raised denominator exponent bounds the omitted coefficients.
This does not require dividing by $n-m$. The chain rule includes each
varying argument and retains the original cut conditions. The complete
evaluator rejects the singular endpoint $n=1$.

## Exact orthogonal polynomials and spherical harmonics

Degrees are nonnegative exact integers for the polynomial constructions.
An unresolved, noninteger, or negative degree stays a named call; no
analytic continuation in the degree is implied. Chebyshev first and
second kind use $T_0=U_0=1$, $T_1=x$, $U_1=2x$; physicists' and
probabilists' Hermite use $H_1=2x$ and $He_1=x$ respectively. Legendre
uses $P_0=1$, $P_1=x$; generalized Laguerre, Gegenbauer and Jacobi take
the normalization of their standard polynomial recurrences. Their
coefficients are polynomial in the shape parameters: apparent poles
from hypergeometric quotients or a degenerate three-term recurrence
(e.g. at special Jacobi $\alpha+\beta$) must not turn into parameter
poles. The Bernoulli polynomial uses the generating series
$t e^{xt}/(e^t-1)$, hence $B_1(x)=x-1/2$.

`associated_legendre` requires the phase keyword explicitly. At
nonnegative integer degree and integer $0\le m\le l$, the Ferrers
normalization is $(1-x^2)^{m/2}P_l^{(m)}(x)$ multiplied by $(-1)^m$
when `condon_shortley_phase=True`. The polynomial factor is exact; for
odd $m$ the principal square root is unavoidable outside a purely
polynomial representation. Off the real Ferrers interval this choice
has cuts where $1-x^2$ is nonpositive real; endpoint values are evaluated
as finite limits. For order $-s$ with $0<s\le l$, multiply the same
unphased derivative factor by $(l-s)!/(l+s)!$. The sign is $+1$ with
`condon_shortley_phase=True` and $(-1)^s$ with it disabled; switching
phase multiplies either signed order by $(-1)^{|m|}$.
Out-of-range degree or order stays unevaluated rather than inventing a
factorial at a negative argument.

`spherical_harmonic` uses $\theta=$ `polar`, $\phi=$ `azimuth`, with
$Y_l^m(\theta,\phi)=$ $( (2l+1)/(4\pi)\cdot(l-m)!/(l+m)!)^{1/2}$
$P_l^m(\cos\theta)e^{im\phi}$ on the angular domain with the
Condon–Shortley phase. The angular formula uses $\sin^{|m|}\theta$
on the real polar range $[0,\pi]$ and for the entire continuation in the
angles; it does not reapply a principal square root outside that range.
No parameter pole is added for an unsupported order. `degree` and
`order` remain exact and discrete.

Exact construction exposes derivatives through the resulting polynomial,
principal power, or entire angular expression. The finite constructor
polls the run budget instead of imposing a polynomial-degree cutoff.
Expansions whose indices do not fit in native integers stay named.
Chebyshev values at $x=\pm 1$ require no expansion and work at any
nonnegative integer degree. Laguerre at zero and Jacobi and Gegenbauer
at $\pm1$ use the endpoint binomial when the effective shape shift is a
small integer. With degree $n$ and shift $a$, a nonnegative $a$ uses
$\binom{n+a}{a}$; for negative $a$ the same polynomial normalization
vanishes once $n\ge-a$. This avoids work proportional to the degree,
without dividing by any expression that could vanish for a shape.
A retained call is not silently differentiated as a polynomial or
evaluated numerically. No integration rules or
compiled-expression operations are added.

## Lambert W and Lerch transcendent

`lambert_w(z, branch=0)` follows the branch and integer-selection contract
in [elementary function rules](elementary-function-rules.md#lambert-w-approved-2026-12-19).
The certified numerical routes are the two real inverse branches of
$w e^w$: branch zero on $[-1/e,\infty)$ and branch minus one on
$[-1/e,0)$. They meet at $w=-1$; this is a branch point, not a pole.
Other branches remain symbolic. Ambiguous real-domain boundaries are not
crossed. With branch fixed, the derivative on the open real branch is
$e^{-W}/(1+W)$; this form is also valid at $W_0(0)=0$, and does not divide
by zero there. The derivative is not finite at the meeting point.
Taylor jets at certified real interior points use the derivatives
$e^{-nW}P_n(W)/(1+W)^{2n-1}$ for $n\ge1$, with $P_1=1$ and
$P_{n+1}=(1+W)P'_n-((3n-1)+nW)P_n$. This follows by differentiating
with respect to $W$ and applying the inverse derivative. It does not
assign an ordinary Taylor jet at either branch's singular points.

`lerch_transcendent(z, s=, a=)` uses the principal powers in
$\Phi(z,s,a)=\sum_{n\ge0} z^n(a+n)^{-s}$, starting at $|z|<1$,
$\operatorname{Re}a>0$. In $a$ the principal powers exclude the
nonpositive real axis: at $a=-n$ the term is a pole for positive integer
$s$, and in general has a branch singularity; apparent singularities can
be removable for nonpositive integer $s$. The continuation in $z$ has
the principal cut $[1,\infty)$ in general. At zero, the value is $a^{-s}$
for finite $s$ and $\Re a>0$. At one, the convergent defining sum equals
$\zeta(s,a)$ when $\Re s>1$ and $\Re a>0$; this value does not define
a derivative across the cut. The defining series certifies the open disk and the right half-plane
in $a$. The tail ratio is bounded by $|z|\exp(|s|/(n+\operatorname{Re}a))$,
using the horizontal segment difference of principal logarithms. A bound
strictly below one makes a certified geometric tail possible; otherwise
return no enclosure.

With $s,a$ fixed within the series domain, the argument derivative is
$\Phi(z,s-1,a+1)-a\Phi(z,s,a+1)$, including at zero. The shift partial
is $-s\Phi(z,s+1,a)$. For the order partial, multiply the summand by
$-\log(a+n)$. From a fixed tail index $N$ the norm of this logarithm
is bounded by $|\log(a+N)|+(n-N)/(\operatorname{Re}a+N)$, by integrating
$1/(a+t)$ along the horizontal segment. The geometric majorant and
its first moment then enclose the differentiated tail on the same disk
and right half-plane. The chain rule uses each varying argument.

For real positive $s$ and $a$, the Mellin representation also certifies
a left continuation outside the disk. With $u=z/(z-1)$, it gives
$(1-u)\sum_{k\ge0}u^k\Delta^k(a^{-s})$, where
$\Delta f(a)=f(a)-f(a+1)$. The factor inserted in the positive Mellin
measure by $\Delta^k$ is $(1-e^{-t})^k\in[0,1]$, so every coefficient
is bounded by $a^{-s}$. The order partial inserts $\log t-\psi(s)$.
The normalized measure is Gamma with shape $s$ and rate $a$, making
the mean of this factor $-\log a$ and its variance $\psi_1(s)$.
The decreasing series for $\psi_1(s)$ bounds it by $s^{-2}+s^{-1}$;
thus the partial coefficients are bounded by
$a^{-s}(1+1/s+|\log a|)$. Both bounds give geometric remainders when
the enclosure proves $|u|<1$. Use the same chart in the overlap near the
negative rim of the disk. All three derivative identities continue on the
principal slit domain. A shifted order or shift still needs a certified
numerical chart. Other exterior charts, uncertain inputs, and the work cap
still fail closed.
At a nonzero rational argument center $z_0$ inside the disk, with
fixed rational order and positive rational shift, the argument jets
use finite combinations of values at shifted orders. The $k$th Taylor
coefficient weights the defining terms by the falling factorial
$n(n-1)\cdots(n-k+1)/(k! z_0^k)$. A power of $n+a$ in this polynomial
subtracts its degree from the order, without changing the shift. At zero
the ordinary defining-series coefficients avoid the inverse powers of
$z_0$ altogether.

For fixed rational $s$ and $a>0$, a germ approaching one from inside
the disk can use the log coordinate $u=\operatorname{Log}z$. Mellin
inversion for $z^a\Phi(z,s,a)$ gives the singular term
$\Gamma(1-s)(-u)^{s-1}$ and analytic coefficients
$\zeta(s-k,a)/k!$ of $u^k$. They are the residues of the Hurwitz zeta
pole and the gamma poles, respectively. At positive integer $s=m$,
the pole at $k=m-1$ collides with the first residue. Cancelling their
residues gives $[\psi(m)-\psi(a)-\log(-u)]/(m-1)!$ as the factor of
$u^{m-1}$, instead of evaluating either pole. The local rule requires a
positive real leading coefficient of $-u$ along the chosen side; it
neither crosses the principal cut nor provides a numerical continuation
outside the disk.

## Jacobi elliptic functions and amplitude

All four functions take `x` and exactly one of `parameter=m` and
`modulus=k` (with $m=k^2$). At real $0\le m<1$, define
$A=\operatorname{am}(x\mid m)$ as the increasing real inverse of
$\int_0^A(1-m\sin^2 t)^{-1/2}\,dt$, with $A(0)=0$. Do not reduce
amplitude into a principal `arcsin` range: it is unwrapped on the real
line. Then $\operatorname{sn}=\sin A$, $\operatorname{cn}=\cos A$, and
$\operatorname{dn}=\sqrt{1-m\sin^2 A}$, positive there. At $m=0$ these
are $\sin x,\cos x,1,x$; at $m=1$ the real limits are
$\tanh x,\operatorname{sech}x,\operatorname{sech}x,\arcsin(\tanh x)$.

The complex argument functions sn, cn and dn continue meromorphically
from zero; do not certify across poles. The amplitude is the analytic
continuation of the local inverse at zero, with the square-root branch
fixed by $A'(0)=1$. It is not a single-valued inverse globally. Its
certified enclosure remains real only, on $0\le m\le1$. Neither real
parameter endpoint is a pole of the four functions at finite real $x$.
Other parameter regions and unresolved boxes fail closed.

The sn, cn and dn enclosures extend to complex arguments at real
$0\le m\le1$. Compute the real triples $(s,c,d)$ at $x=\Re z$ with
parameter $m$, and $(t,u,v)$ at $y=\Im z$ with parameter $1-m$.
Combine imaginary-argument transformation and addition formulas, clearing
the common factor $u^2$ before interval division. The common denominator
is $u^2+ms^2t^2$, and the three numerators are $sv+itucd$,
$cu-istdv$, and $dvu-imstc$, respectively. The cleared form covers
regular points where $u=0$. A box whose denominator cannot be separated
from zero is not certified. At $m=0$ use the trigonometric values; at
$m=1$ use the hyperbolic values with the same pole check through division.
This continuation does not select a branch of the complex amplitude.

At fixed rational $0<m<1$, the first imaginary pole pair $\pm iK(1-m)$
uses exact quarter-period translations. With $k=\sqrt m$, the three
functions at $w+iK(1-m)$ are $1/(k\operatorname{sn}w)$,
$-i\operatorname{dn}w/(k\operatorname{sn}w)$, and
$-i\operatorname{cn}w/\operatorname{sn}w$. Conjugation reverses the two
imaginary signs at the lower pole. The origin Taylor jets thus give
Laurent germs, not a finite value at either pole. The amplitude has no
such meromorphic chart here.

On that real branch with fixed parameter,
$\operatorname{sn}'=\operatorname{cn}\operatorname{dn}$,
$\operatorname{cn}'=-\operatorname{sn}\operatorname{dn}$,
$\operatorname{dn}'=-m\operatorname{sn}\operatorname{cn}$, and
$A'=\operatorname{dn}$. Differentiation retains the real-argument and
parameter guards. For $0<m<1$ use implicit differentiation of
$F(A\mid m)=x$. The partial at fixed $x$ is
$\big[(1-m)x\operatorname{dn}-E(A\mid m)\operatorname{dn}+m\operatorname{sn}\operatorname{cn}\big]/[2m(1-m)]$.
Here the incomplete second-kind integral uses the unwrapped real amplitude.
At the endpoints the removable parameter partials of $A$ are
$(\operatorname{sn}\operatorname{cn}-x)/4$ at zero and
$(x\operatorname{dn}-\operatorname{sn}/\operatorname{dn})/4$ at one,
obtained by taking the parameter derivative of the original integrand at
fixed amplitude before using the inverse rule. The other parameter partials
follow from $\operatorname{sn}=\sin A$, $\operatorname{cn}=\cos A$, and
$\operatorname{dn}^2=1-m\operatorname{sn}^2$. The chain rule retains both
contributions when $x$ and $m$ vary together.
At a fixed rational parameter in $[0,1]$, the coupled system gives Taylor
jets at rational real argument centers. At a nonzero center the seeds
are the values of the three Jacobi functions there, and the amplitude
uses its unwrapped value. Along real argument paths with a fixed
parameter, continuity gives finite limits by substitution. On unbounded
real paths at fixed rational $0\le m<1$, the unwrapped amplitude tends
to the corresponding signed infinity. If the argument eventually varies
continuously, sn and cn oscillate over $[-1,1]$, and dn over
$[\sqrt{1-m},1]$ (constant at $m=0$). At $m=1$, the real endpoint
formulas instead give sn tending to $\pm1$, cn and dn to zero, and
the amplitude to $\pm\pi/2$.

For $0<m<1$ the real descending Landen transformation uses the
arithmetic/geometric mean iteration. From $a_0=1$, $b_0=\sqrt{1-m}$,
set $a_j=(a_{j-1}+b_{j-1})/2$, $b_j=\sqrt{a_{j-1}b_{j-1}}$, and
$k_j=(a_{j-1}-b_{j-1})/(2a_j)$. Starting at the amplitude for
argument $2^j a_j x$ and parameter $k_j^2$, recover the preceding phase
by halving the sum of the current phase and $\arcsin(k_j\sin(\text{phase}))$.
For the terminal phase approximation $u=2^j a_j x$, the error is at most
$|u|k_j^2$: the derivative of the terminal amplitude is between
$\sqrt{1-k_j^2}$ and 1, and $1-\sqrt{1-k_j^2}\le k_j^2$. Widen before
descending and leave all arithmetic rounded outward.

## Cylindrical Bessel, Airy, Hankel and spherical Bessel functions

The cylindrical functions take a required `order=`. `bessel_first_kind`
and `modified_bessel_first_kind` are the principal $J_\nu(x)$ and
$I_\nu(x)$, normalized by their $(x/2)^\nu/\Gamma(\nu+1)$ series.
For noninteger order the principal power has cut $(-\infty,0]$; for
integer order both functions are entire in $x$, with negative integer
orders handled by reflection ($J_{-n}=(-1)^nJ_n$, $I_{-n}=I_n$).
The apparent gamma singularity at a negative integer order is removable,
not a pole. At zero, use the series limit when finite, not a totalized
power.

`bessel_second_kind` and `modified_bessel_second_kind` are the principal
$Y_\nu$ and $K_\nu$ on the same slit plane. The origin is excluded:
$K_\nu$ is singular there for real orders, while $Y_\nu$ can have a
finite limit (for example a negative half-integer order). At noninteger order they are the connection formulas
$Y_\nu=(\cos(\pi\nu)J_\nu-J_{-\nu})/\sin(\pi\nu)$ and
$K_\nu=\pi(I_{-\nu}-I_\nu)/(2\sin(\pi\nu))$. Integer order is a
removable parameter singularity, with a logarithmic-series limit; never
evaluate the connection formula by dividing by zero. At a supported fixed
noninteger rational order, a positive-side origin jet combines the
first-kind Puiseux streams at the order and its reflection. The common
remainder uses the smaller first omitted exponent across both streams.
The $x$ derivatives of $J_\nu,Y_\nu$ are $(F_{\nu-1}-F_{\nu+1})/2$, that of $I_\nu$
is $(I_{\nu-1}+I_{\nu+1})/2$, and that of $K_\nu$ is
$-(K_{\nu-1}+K_{\nu+1})/2$. A varying order is not silently dropped.
When $x$ is known positive, orders $\pm 1/2$ reduce exactly to their
starting functions: with scale $\sqrt{2/(\pi x)}$, these are cosine
and sine for $J_{-1/2}$ and $J_{1/2}$, sine and negative cosine for
$Y_{-1/2}$ and $Y_{1/2}$, and hyperbolic cosine and sine for
$I_{-1/2}$ and $I_{1/2}$. Both $K_{\pm1/2}$ reduce to
$\sqrt{\pi/(2x)}e^{-x}$. This reduction leaves an argument not certified
positive as a named Bessel value, subject to its principal domain.
On that axis the adjacent-order recurrence continues the bases through
orders $\pm 33/2$; larger orders remain in the Bessel form.

`airy_ai(x)` and `airy_bi(x)` are entire solutions of $f''=xf$.
Their values and slopes at zero are $(3^{-2/3}/\Gamma(2/3),-3^{-1/3}/\Gamma(1/3))$
and $(3^{-1/6}/\Gamma(2/3),3^{1/6}/\Gamma(1/3))$ respectively.
There is no parameter pole. The two entire series from those initial
values also give their derivatives term by term. At a regular nonzero
center, the value and slope at the center seed the translated ODE
recurrence for the Taylor coefficients. To enclose the slopes away from
the origin, use the order-$2/3$ connections with $z=2x^{3/2}/3$:
$\operatorname{Ai}'(x)=-x K_{2/3}(z)/(\pi\sqrt3)$ in the right sector,
and $\operatorname{Bi}'(x)=x[2I_{2/3}(z)/\sqrt3+K_{2/3}(z)/\pi]$
on the positive real ray. The latter uses the order reflection of $I$
to sum positive terms. For $x=-s$ on the negative real ray, the slopes
are $s(J_{2/3}+Y_{2/3}/\sqrt3)/2$ and
$s(J_{2/3}/\sqrt3-Y_{2/3})/2$, respectively, at the positive
argument $2s^{3/2}/3$. Use these charts from modulus 16 along the
real rays, or real part 16 in the sector $|\Im x|\le\Re x$ for Ai.
Elsewhere keep the derivatives of the entire series. These evaluation
charts do not create new cuts for the Airy functions.

`hankel_first_kind` and `hankel_second_kind` are $J_\nu+iY_\nu$ and
$J_\nu-iY_\nu$ with the same cut and origin exclusion as $Y_\nu$.
Their argument derivatives use the cylindrical difference recurrence.
`spherical_bessel_first_kind` and `spherical_bessel_second_kind` are
$\sqrt{\pi/(2x)}(J_{\nu+1/2}(x),Y_{\nu+1/2}(x))$ on the principal
slit plane; the factor $(x/2)^{\nu+1/2}$ combines with the square root
on that sheet. At nonnegative integer degree the first kind extends to
an entire function, and the second kind is meromorphic in $x$ with a
pole at zero. At regular nonzero arguments either derivative is
$\nu F_\nu/x-F_{\nu+1}$, equivalently
$(F_{\nu-1}-F_{\nu+1}-F_\nu/x)/2$. The composition rule is
guarded on the principal slit plane and excludes the quotient at zero.
On the positive side at the origin, Hankel jets use $J\pm iY$ and
spherical jets for supported rational orders use the cylindrical jet
with its shifted order and square-root scale. For supported
nonnegative integer spherical degree $n$, there is no cut at the
origin: the first kind has a Taylor germ starting with
$x^n/(2n+1)!!$, while the second kind has a Laurent germ starting
with $-(2n-1)!!x^{-n-1}$. With starting exponent $r$, the ratio of
successive coefficients of $x^{r+2k}$ is
$-1/[2k(2k+2r+1)]$ for $k\ge1$. The even steps do not hit the other
indicial root, so no logarithmic term is required.

For a positive rational argument center and fixed rational order, the
cylindrical, Hankel, and spherical Taylor jets start at the value and
adjacent-order slope. Translate $x^2 F''+b xF'+(\epsilon x^2-\nu(\nu+b-1))F=0$
about the center: $b=2$ for spherical functions and 1 otherwise,
and $\epsilon=-1$ for $I,K$ and 1 otherwise. Its nonzero leading
coefficient gives a triangular coefficient recurrence. Compose this jet
with the supplied argument series.

Along the positive real ray with fixed real order, the cylindrical,
Hankel and spherical limits are zero except for $I_\nu$, which diverges
to $+\infty$. The Hankel rotation of the bounded $K_\nu$ tail gives
$O(x^{-1/2})$ there, and the spherical scale can only decrease that
bound. For $I_\nu$ the power-series coefficients are eventually positive
and a later positive power dominates any finite initial part. Along
that ray $\operatorname{Ai}$ tends to zero by its $K_{1/3}$ connection,
and $\operatorname{Bi}$ tends to $+\infty$ by its positive linear term
and nonnegative higher terms. On the negative real ray both Airy solutions decay to zero:
their Bessel connections are oscillatory with an envelope
$O(|x|^{-1/4})$. These are not direction-independent limits at complex infinity.

Certified evaluation starts with bounded power series and connection
formulas whose denominators are certified nonzero, using integer-order
formulas where they are supported. For sufficiently large positive real
$x$ and $a=\nu+1/2$ in $(0,65]$, scale $I_\nu(x)$ by
$\sqrt{2\pi x}e^{-x}$. The scaled value is the integral of
$e^{-t}t^{a-1}(1-t/(2x))^{a-1}/\Gamma(a)$ from zero to $2x$.
Expand the binomial only for $0\le t\le x$, where the Taylor
remainder factor at order $N$ is bounded by $2^{N+1}$. Account
separately for the integral from $x$ to $2x$ and the cost of extending
each retained moment to infinity. Both remote errors are bounded by
polynomial-moment factors times $e^{-x/2}$. This certifies the finite
sum without treating the asymptotic expansion as convergent. Negative
integer orders use the same chart by reflection. Airy uses bounded entire series,
a decaying K connection in a sector about the positive ray for Ai,
bounded Laplace moments on the growing positive real ray for Bi, and
a bounded Hankel connection on the negative real ray for both functions.
Hankel and spherical enclosures compose the cylindrical enclosures.
For the first-kind $J$ and $I$, the order partial differentiates the
principal first-kind series on the argument slit plane. In the right
half-plane of $\nu+1$, the initial term acquires the factor
$\log(x/2)-\psi(\nu+1)$; each subsequent ratio differentiates its
factor $1/(\nu+j)$. For other orders a bounded prefix starts with a
right-half-plane reciprocal gamma and uses its recurrence backwards.
Multiplying by the intervening parameters, instead of dividing by them,
retains the derivative at their removable zeros. When successive
undifferentiated terms contract by at most one half, the differentiated
tail is bounded by a geometric sum and its first moment. The chain rule retains both partials if both
argument and order vary; an integer order does not remove the cut for a
varying order. For $Y$ and $K$ the order partial differentiates the
connection formulas away from integer orders. At exact integer orders
it instead differentiates the adjacent-order recurrence. Order reflection
supplies the starting partials: $\partial_\nu K_0=0$ and
$\partial_\nu Y_0=-\pi J_0/2$. The shifted $Y$ partial
$\partial_\nu Y_\nu+\pi J_\nu/2$ and the $K$ partial then start with
zero at order zero and $Y_0/x$ or $K_0/x$ at order one. Hankel and
spherical order partials compose the cylindrical ones on the same slit.
Unsupported regions, ambiguous cuts or removable parameter singularities
without a certified limit, and unproved precision all fail closed.

## Hypergeometric series: parameter poles and the principal branches

`hypergeometric(z, upper=[...], lower=[...])` takes both lists, including
empty lists. For $p\le q$ the defining series is entire in $z$. For
$p=q+1$ the principal continuation from zero has its conventional cut
$[1,\infty)$; the numerical series does not evaluate on that cut. For
$p>q+1$ only terminating series are evaluated. Lower parameters at
nonpositive integers are singular unless the finite series ends before
the first zero denominator. The derivative multiplies by the ratio of the
products of the upper and lower parameters and increments both lists. The
rule is termwise on the disk of the series and continues to the slit
plane. The lower-parameter guard excludes singular cases from this
derivative formula; it is absent where the series ends in time.

`appell_f1(x, y, upper=a, upper_per_variable=(b1, b2), lower=c)` requires
exactly two per-variable upper parameters. The principal branch continues
the bidisk series with the usual slits $[1,\infty)$ in each variable. A
nonpositive integer lower parameter is singular unless termination
precedes the first zero denominator. The two partials multiply by
$a b_1/c$ and $a b_2/c$, respectively, incrementing $a$, $c$ and only the
corresponding $b_i$. No rule drops a parameter derivative.

The enclosures sum the defining terms or total-degree shells, then use a
uniform bound below one for the ratios of an absolute majorant. Appell's
shell bound uses the binomial convolution of the two per-variable
majorants. Outside the certified series region or when the requested
accuracy exceeds its limits, evaluation fails closed. The Lean series
proofs justify the shifts and termwise derivatives under summable
majorants. Neither function is produced by integration rules.

For Gauss's ${}_2F_1$ the evaluator can also use Pfaff's map
$z\mapsto z/(z-1)$ with the principal prefactor $(1-z)^{-a}$.
Appell's Euler transformation applies the analogous map to both
arguments, replacing $a$ by $c-a$ and multiplying by
$(1-x)^{-b_1}(1-y)^{-b_2}$. Each source box must avoid the respective
cuts and each image must fit the proven series domain. When just one
Appell axis terminates, the evaluator can instead sum the finite
polynomial in that variable with Gauss coefficients in the other.
Neither transformation extends a nonterminating series to its cut.

At the argument origin, fixed rational parameters admit exact Taylor
coefficients, including terminating polynomials when no denominator
vanishes before the last retained term of the polynomial. Appell's
unweighted total-degree coefficients come from the generating function
$(1-xt)^{-b_1}(1-yt)^{-b_2}$; the tail bound still uses the absolute
binomial majorant, not the size of the computed shell. With finite
upper parameters and positive lower parameter, an exact zero Appell
argument reduces the function to Gauss in the other argument.
The exact Gauss parameters $(1,1;2)$ admit the logarithm quotient on the
positive real interior away from zero. Exact, equal, regular Appell
parameters $a=c$ let the bidisk series separate into two binomial factors;
equality of rounded parameter boxes is not used for cancellation.
