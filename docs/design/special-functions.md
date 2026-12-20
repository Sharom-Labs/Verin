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
(entire, no cuts); exponential, sine, cosine, and logarithmic integrals and the incomplete
gamma functions; `polylog`; elliptic integrals; `hypergeometric` and `appell_f1`. Meijer G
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
