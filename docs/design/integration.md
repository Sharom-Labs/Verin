# Integration and the operation framework

Approved decisions, 2026-12-17. Open items are in [open questions](open-questions.md).

## Order

`integrate` is built first, and the shared framework for `simplify`, `solve`, and
`integrate` (methods, steps, evidence) is built through it. `solve` comes second, `simplify`
last.

Why `integrate` first: every antiderivative is certified the same way whatever method found
it (differentiate and compare, through `derivative` and the `taylor_at_points` checker); the
result is one expression plus conditions; the first algorithms (polynomials, rational
functions by Hermite reduction and Lazard–Rioboo–Trager) use machinery Verin already has.

For real quadratic denominators whose generic coefficient case is not
compact, polynomial division leaves a multiple of the denominator's
logarithmic derivative and a constant remainder. Complete the square for
the latter, split by the sign of the discriminant, and use a rational
primitive at a double pole. Linear and constant denominators are the
zero-leading-coefficient cases. This uses the explicit discriminant
condition rather than asking which parameter must vanish to produce it.
The algorithms that fill Rubi's residuals and the integrals in a radical
chart's coordinate use it too, but only where the logarithmic algorithm's
answer is incomplete (for example `∫ 1/(b t² + a d − b c)`).

Two more cases follow the logarithmic algorithm over the parameters, again
only where its answer is incomplete (in `auto` and in the algorithms behind
Rubi's residuals and radical charts):

- **A denominator over ℚ** (up to a factor free of `x`) with a numerator
  over the parameters, such as `∫ (u + v x)/(x³ + 1)`: by linearity in
  the parameters. The numerator is `Σ cₖ Pₖ`, with `cₖ` a monomial of the
  parameters over a polynomial in them and `Pₖ` over ℚ, so the integral is
  `Σ cₖ ∫ Pₖ/d`, each integral over ℚ. Nothing is divided by the
  numerator's coefficients, so the answer needs no condition on them;
  the logarithmic algorithm over the parameters inverts polynomials in
  them (`u² − u v + v² ≠ 0`) that no parameter solves linearly.
- **A binomial factor `xⁿ + c`** (`n` = 3, 4, 6, or 8, and `c` free of `x`
  but not `κ` below), every other factor of degree at most two, such as
  `∫ 1/(a + b x³)` or what a chart makes of `∫ x^(5/3)/(a + b x)`. The
  residues are then roots of a degree-`n` polynomial over the parameters.
  Where `c/κ > 0`, put `x = ρ s` with `ρ = (c/κ)^(1/n)`, so that
  `xⁿ + c = (c/κ)(sⁿ + κ)`. `κ` has the sign of `c` and makes `sⁿ + κ`
  split into linear and quadratic factors over ℚ: `s³ ± 1`, `s⁴ − 1`,
  `s⁴ + 4 = (s² − 2s + 2)(s² + 2s + 2)`, `s⁶ − 1`,
  `s⁶ + 27 = (s² + 3)(s² − 3s + 3)(s² + 3s + 3)`, and `s⁸ − 16`. In the
  scaled integrand `ρ` is a positive indeterminate with `ρⁿ` replaced by
  `c/κ`, so its antiderivative holds at `ρ = (c/κ)^(1/n)`, and at
  `s = x/ρ` it is one of the input. The answer is split on the sign of `c`,
  and on the points where `c` or the leading coefficient vanishes, as the
  rational algorithm splits on its coefficients. Several binomials
  (`(a + b x³)(c + d x³)`) are first separated by partial fractions over
  the parameters, split on the conditions that inverts. There is no such
  form for `x⁵ + c`, or for `x⁸ + c` with `c > 0`, whose real factors
  need `√5` or `cos(π/8)`. Each answer must pass the independent
  derivative check before it is used.

## When no method succeeds

`integrate` returns the integral **unevaluated**: an integral value that can still be
differentiated (`e.integrate.lazy(x).derivative(x)` gives `e`, as in
[evaluation and laziness](evaluation-and-laziness.md)), evaluated numerically, or retried. It
does not raise.

## Answers that depend on parameters, and partial answers (approved 2026-12-17)

`integrate` returns a **complete case split**: a piecewise value whose branches cover every
input. `∫ xⁿ dx` is `log(x)` for `n = -1` and `x^(n+1)/(n+1)` otherwise.

A case Verin can't solve is a branch whose value is the **unevaluated integral** itself:

```
∫ xⁿ dx = ⎧ x^(n+1)/(n+1)    if n ≠ −1
          ⎩ ∫ xⁿ dx           if n = −1
```

- Branches are labeled by conditions, never by listed points, so infinite sets are fine
  (`n ∈ ℤ and n ≤ −1`, `x = kπ for some k ∈ ℤ`, sets defined by a property).
- When the unsolved set can't be described, the last branch is **otherwise**: branches are
  tried in order, so the value is always total. The otherwise branch may also cover points
  that are solvable (information lost), never wrong.
- The result stays an `Expression`: it composes, differentiates, evaluates numerically, and
  can be retried. Nothing in it is ever false.
- The user always knows the answer is partial: the unevaluated branch prints with the result,
  and a query (name to approve, e.g. `.is_complete()`) answers it in code.
- No exceptions and no separate result type (both considered and rejected). `solve` and
  `simplify` follow the same pattern (for `solve`: known solutions plus an unevaluated
  remaining part under its condition).
- Never Mathematica's generic answer without a condition.

[Piecewise values](piecewise.md) are built and carry partial integration
answers. Their guards stay on the branch that uses them (see
[construction and conditions](construction-and-conditions.md)).

## Definite integrals (approved 2026-12-18)

`e.integrate(x, over=(a, b))` uses the same `over=` as `sum` and `product`.
Omit it for an antiderivative. A pair is oriented; reversing it changes
sign. A real set interval such as `Interval(a, b, left_open=True,
right_open=True)` is not oriented: a reversed set interval is empty.
Multiple variables can bind over a set describing a region. Regions
without a supported integration method stay scoped and unevaluated.
The integration coordinates are bound only in the integrand, not in
bounds. For example, the upper `x` in `integral(f(x), x, (0, x))` is
free. The original coordinate names are used for display, not identity.

A definite integral is deferred. Symbolic evaluation uses the fundamental
theorem only where it proves the required continuity and checks the open
path against the coordinate's declared domain. For implemented real
paths, it can split at isolated zeros of polynomial denominators and at
branch boundaries it can locate. Each side and each infinite endpoint
is evaluated independently. A proven infinite or non-existent endpoint
limit returns `no_limit(integral(...), improper_endpoint(point, side,
limit))`, where `side` is −1 (from the left), 1 (from the right), or 0
(at infinity). Opposite divergent sides are never cancelled as a
principal value. Unknown endpoints and unproved continuity stay
unevaluated. For a continuous integrand with a moving real endpoint, an
unevaluated definite integral can still be differentiated by the
fundamental theorem when the engine proves continuity. Parameter cases
and finite continuous partial answers retain
the unsolved part. Resource stops use `incomplete(...)` with the request,
including its bounds, so the call can be retried.

If the fundamental theorem route cannot decide an automatic integral,
a residue fallback handles rational functions over `ℚ` on the whole
real line and on either half-line. A proved real symbolic endpoint can
be used if translating the density and its weight to that endpoint
puts them in a supported contour class. This does not relax any of
that contour's pole, branch, or tail conditions.
Denominators are reduced
before checking their poles; the routine does not assume a parameter sign
or return an unmarked principal value. For an absolute logarithm on an
improper path, the contour is tried before constructing a primitive
that would need separate real cells.

| Contour | Weight | Conditions checked before returning a value |
| --- | --- | --- |
| Upper semicircle | `1` | No real poles. The denominator degree exceeds the numerator degree by at least two. |
| Upper semicircle | `sin`, `cos`, or `exp(i⋅)` of a real affine phase with a proved nonzero frequency | Degree gap at least one, to make the arc vanish and ensure one-sided convergence. A real pole must be absent or a simple pole canceled by a zero of the requested sine; the indentation accounts for it in the auxiliary complex contour. |
| Upper semicircle and reflection | Sine or cosine on a half-line | The same pole and degree checks, and an even extension about the finite endpoint (odd rational factor for sine, even for cosine, with zero phase in the translated coordinate). |
| Keyhole about the positive ray | `1` or a nonnegative integer power of the logarithm of a rational affine function (optionally in absolute value) | Translate the logarithmic branch point to the endpoint; split the whole line there. The rational function must be regular at the small circle, and the degree gap must be at least two. A pole in the open ray is allowed only at an exact zero of the requested logarithm, with order at most the logarithmic power. |

A nonzero rational factor times a real exponential of nonzero rational
slope cannot converge at its growing end. Beyond the last real zero and
pole the rational factor has a fixed sign and is asymptotic to a nonzero
power-law term; exponential growth dominates that term. For an interval
containing that end, report divergence there, with the sign of the
one-sided primitive limit. Opposite infinities cannot cancel on the full
line. The test does not imply convergence at the decaying end or at a
finite pole on the path.

For a projective logarithm of a power of a ratio of real linear factors,
the argument can tend to a unit value at the original infinities. A log
power then cancels the projective Jacobian pole: if the rational density
has signed degree gap $g$, require the log power to be at least $2-g$.
The limiting argument must be $+1$ for the principal logarithm or have
absolute value $1$ for the absolute-value argument. The branch points and
all remaining poles still require independent convergence checks.

A rational ray may have a symbolic real endpoint $c$. Keep the poles in
original coordinates and use the branch weight $\operatorname{Log}(-s(z-c))$
for direction $s=1$ or $-1$. Every real pole of the reduced rational factor
must be proved strictly outside the closed ray. This preserves the degree-gap
condition without adjoining $c$ to the coefficient field.

The keyhole also accepts `log(c (x-r)^n)^m` for a nonzero integer `n`
(including a pole of the argument at `r`). After proving this monomial
identity by rational translation, reduce each ray to `n^m (log(t)+b)^m`
where `b` includes the principal imaginary shift on a negative argument.
The same endpoint and degree-gap checks apply. A real pole of the
rational factor is removable only at a proved zero of the requested
logarithm and within the same order bound as for the affine case. The
positive root of $|c| t^n = 1$ may be algebraic: exact divisibility by the
pole's minimal polynomial proves cancellation. If the requested branch
adds $i\pi$ instead of taking the absolute value, the pole is not removable.

For higher powers of a logarithm on the whole line, its argument can
also be a constant times a power of a rational Möbius coordinate
$t=(x-a)/(x-b)$ with $a\ne b$. Change coordinates with the absolute
Jacobian $|a-b|/(t-1)^2$. The degree gap in the original rational factor
makes the density regular at $t=1$, which represents the two original
infinite endpoints. The new gap test at infinity checks the original
logarithmic pole at $b$; the small circle checks the zero at $a$.
Each ray checks surviving rational poles separately. Finite exclusions
from rational nonzero guards do not change a convergent integral. A negative
principal branch contributes its own $+i\pi$ before taking powers.
The corresponding half-line can use reflection about $(a+b)/2$ if
the rational factor is even there, the logarithm has unit absolute
scale and an even moment power, and the logarithm is real on both
rays (absolute form or a positive principal argument).

A half-line starting at $a$ or $b$ maps to one of $(0,1)$ and
$(1,∞)$, plus the entire negative ray if it crosses the other branch
point. At unit absolute scale with a real logarithm on the positive
ray, inversion negates the logarithm. If the transformed rational
density under inversion changes by the same sign as the logarithmic
power, either positive interval gives half the positive keyhole.
The negative ray, if present, is checked separately and added with
its own branch. Inversion does not waive the convergence tests at
zero, infinity, or any real pole on the extended positive ray.

Exact multiples of `π/2` are stripped before the affine phase check.
For sine and cosine this rotates the projection, so the parity test and
removable-pole test run in the translated phase. For a complex exponential
the turn contributes an exact power of `i` to the whole-line result.
The affine coefficients may be nonrational real constants when the sign
of the frequency is proved. Reflection still requires zero translated
phase and even parity. For a simple real pole, exact reduction of the complementary projection
to ±1 also establishes a removable sine or cosine zero. The indentation
uses that signed exponential boundary value; a surviving pole, or a pole
of order at least two, is not accepted. Independent oscillatory quadrature
also accepts exact real offsets at rational nonzero frequency.
With zero translated phase and degree gap at least two, the arc also
vanishes at frequency zero. The symbolic cosine transform can then use
the absolute frequency without a sign assumption. For the sine transform,
use the absolute frequency and multiply by the sign at nonzero frequency;
at zero the integrand itself vanishes. This also covers the conditionally
convergent degree-gap-one sine transform. The parity and real-pole checks
are unchanged.
For a whole-line rational factor with degree gap at least two and no real
poles, arbitrary real phases also work without a frequency sign assumption.
First compute the zero-phase complex transform at the absolute frequency;
its real component is even and its imaginary component is odd in frequency.
Restore the sign, rotate by the phase, and take the requested projection.
Absolute convergence permits the zero-frequency value as well.

For a rational-frequency half-line wave, a complementary method removes
an elementary endpoint term when one exists. For $R(t)e^{i\omega t}$,
solve $V''+\omega^2V=-\omega R$ in rational functions, so that
$e^{i\omega t}(-V'/\omega+iV)$ is a primitive. The rational factor
must have no poles on the closed ray and degree gap at least one;
this also forces its primitive coefficient to decay. Include the phase
in the finite endpoint term. At zero translated phase, when the rational
factor has no real poles, split it by parity: the matching component uses
the reflected semicircle and the complementary component can use the
endpoint equation. A zero-phase sine also permits an isolated simple
pole of the rational factor at the ray origin. First exclude all other
real poles. The sine zero cancels the pole on both sides, and splitting
by parity confines it to the odd factor. Use the indentation only in
that factor's reflected semicircle; the even factor stays regular.
The reflected component can converge conditionally.
For a real exponential $e^{\omega t}$ use $Y'+\omega Y=R$ instead. A
negative rate on the translated positive ray forces the primitive to
vanish at infinity even if $Y$ grows polynomially, and regularity at the
finite endpoint and throughout the ray is still required. These reductions
leave the integral unresolved when neither the rational endpoint equation
nor the residue contour can supply the required terms.

On the whole line, `log(abs(a(x)/d(x)))` also splits into affine
logarithms when the reduced argument has only rational real zeros and
poles. Each separated integral must independently converge.


For a single rational logarithm on the whole line, choose each nonreal
zero or pole from the lower half-plane of its conjugate pair. On the
real boundary the pair contributes twice the real part of `Log(z-r)`.
A real root contributes its own upper boundary logarithm. Their linear
combination is analytic in the open upper half-plane, so the real part
of the semicircle residue sum gives the `log(abs(·))` moment. This
requires a degree gap of at least two. For a real pole of order $m$
of the rational factor, the irreducible pole factor to the power $m$
must divide the reduced log argument’s numerator minus its denominator.
For an absolute logarithm, the sum is also allowed. This proves that
the requested logarithm vanishes through the full pole order. The
auxiliary analytic weights may still have an imaginary or real principal
part, respectively, which the projection removes. A clockwise indentation
then leaves half the usual residue contribution at the boundary pole.
At real zeros and poles of the log argument, the boundary growth
is logarithmic and the small arcs vanish. For the principal `log`, a
second analytic weight represents the imaginary part: start with `iπ`
if the argument is negative at positive infinity, and add signed
upper-boundary `Log(z-r)` terms at its odd-order real zeros and poles.
Each such term adds or removes `π` from the imaginary part to the left
of `r`. Take the imaginary part of this second residue sum. Even-order
real zeros and poles do not change the sign.
On a half-line, reflection around its finite endpoint also works when the
rational factor and the logarithmic weight are even in that coordinate.

A single rational logarithm can itself supply one degree of decay.
When its numerator and denominator have equal degree and the requested
logarithm tends to zero (leading ratio `+1`, or `±1` in absolute form),
the auxiliary analytic weights are $O(1/z)$ and a rational factor of
degree gap one suffices. Finite pole and branch checks are unchanged.
On a half-line an odd rational factor can also reflect against an odd
real logarithm: require inversion of the argument under reflection,
and positivity throughout the line for the principal branch. Independent
quadrature inverts the tail and bounds the Taylor remainder of the
product before dividing by the tail coordinate; its constant term
vanishes, so that division is regular.

If the rational factor is not even, first try the substitution $t=1/s$
about the translated ray's endpoint. When the logarithm is invariant or
changes sign under inversion, average the original rational factor with
$\pm R(1/t)/t^2$ before testing reflection. Exact rational identities
establish inversion of the log argument. The sign-changing principal
log requires a positive argument throughout the ray; its absolute-value
form does not. This fold requires the original rational factor to have
no poles on the closed ray and degree gap at least two, so cancellations
introduced by the fold cannot hide divergence. Zeros and poles of the
log argument are locally integrable under those checks.

A line or half-line weighted by an integer power of a rational logarithm also
admits a boundary reduction when Hermite reduction finds the density to
be the derivative of a proper rational function $G$. It must have no
pole on the path, and at any zero or pole of the log argument $A$,
$G$ must vanish. We prove the latter by testing that the reduced
$G A'/A$ has no pole on the path, because $A'/A$ has a simple pole
with nonzero residue at every branch point. This makes the boundary
terms from either side of those points zero. At infinity $G$ decays at
least as $1/t$ and the logarithm is $O(\log t)$, while $G A'/A$ is
$O(t^{-2})$ or smaller. Thus each reduction is absolutely convergent.
Repeat with the new density and one lower logarithmic power. At both
ends of the whole line the boundary vanishes, and a rational semicircle
closes the remaining integral. On the half-line a rational keyhole
evaluates the last term. A regular finite endpoint retains the
original logarithm, including $+i\pi$ on the negative principal bank.
No principal-value interpretation is needed.

Translations and reflection use rational coordinates. On the reflected
part where the affine argument is negative, the principal logarithm
without absolute value adds `+iπ` to the real logarithm. The keyhole
uses the jump of `Log(-z)` between the two banks. Its higher
powers give a triangular system for the real logarithmic moments. At a
removable pole the two bank germs have the same principal part after
combining the moments. Their two detours then contribute one clockwise
residue, with no principal-value convention for the original integrand. The
residues use truncated expansions in the exact algebraic field at each
pole (including repeated poles), with the pole location certified by
root isolation.

A strictly damped oscillatory rational density on a half-line can also use
a boundary evaluation. For a rational real and imaginary rate, solve
the rational coefficient equation over $\mathbb{Q}(i)$ after translating
and orienting the ray. Then the remote endpoint is zero, even when the
rational coefficient grows polynomially. Require no path poles and a zero
Risch remainder; use the real or imaginary part for a cosine or sine
multiplied by the decaying exponential. Unsupported half-line transforms,
for example a decaying real exponential times a rational function with a
pole off the integration ray, are not assigned a semicircle formula. Tests compare
contour answers with independent interval quadrature and bound the omitted
endpoint tails; no evidence is inferred from the indefinite checker.

`.numeric()` takes the scoped integrand directly, even if the symbolic
integrator has no antiderivative. An absolutely convergent rational ray can
also be compactified via
`x=a±u/(1-u)`: cancel the powers of `1-u` against the Jacobian before
certifying the transformed integrand on `[0,1]`. The same test splits
whole-line paths into two rays. A pole on a compact panel still prevents
certification. For a real sine or cosine with nonzero rational frequency
and a rational factor decaying at least as `1/x`, integrate the tail by
parts repeatedly. Cauchy's estimate on disks of radius `x/2` bounds the
remaining derivative once the leading denominator term dominates. At an
exactly canceled simple sine pole, a Taylor polynomial for the local
quotient and a real remainder bound cover the removable singularity. For a
real affine exponential decaying on the ray, bound the rational factor
by a power of `x` and the tail by a slower exponential. Both estimates
leave certified finite panels and do not depend on the exact contour
method. For an imaginary affine exponential, quadrature encloses the
real and imaginary components separately. An odd component is exactly
zero only after both rays have been checked. For a rational logarithm
without a pole or branch point on the ray, reciprocal coordinates split
the distant tail into an ordinary smooth Taylor panel and a rational
factor times a logarithmic endpoint. Integrate that factor's Taylor
coefficients against the exact logarithmic moments and bound the rest
using leading-term dominance and Cauchy's estimate. On supported finite real intervals it
integrates a Taylor polynomial on each panel and encloses the remainder
with an interval bound on the next derivative. The finite panel engine
supports direct hyperbolic terms (`sinh`, `cosh`, `tanh`) using their
exponential Taylor jets; it rejects panels that cannot exclude a pole.
For supported infinite
paths it also uses reciprocal coordinates for inverse powers or an
exponential envelope for concave quadratic exponents. If it cannot prove
an enclosure at the requested precision, it declines; it never falls back
to evaluating a symbolic antiderivative. The antiderivative checker is not
an independent certificate of the definite result.

## Following the variable's domain (approved 2026-12-17)

Antiderivatives follow the variable's domain; ignoring it is a correctness bug. `∫ 1/x dx` is
`log(|x|)` for a real `x` and `log(x)` for a complex `x` (Verin's default). Whether formulas
valid only off a branch cut carry a guard is decided once for `derivative` and `integrate`
together (open question).

## Methods

`method=` follows the project-wide convention approved 2026-12-09 (it says how, never what;
`method="auto"` by default, as in `e.simplify(method="trig")` in
[architecture](architecture.md)). Which method produced a result comes from the existing
recording and `describe()` ([certification](certification.md)); nothing new is needed.

## Branch cuts (approved 2026-12-17)

Formulas that hold only off a branch cut carry that condition as a guard, in `derivative` and
`integrate` alike, because formal certification requires it (Mathlib's
`Complex.hasDerivAt_log` holds only on the slit plane). Facts drop the guard when they prove
it (`x > 0`; real `x` takes `log(|x|)`). `derivative` carries them as built 2026-12-17 (see
[derivatives](derivatives.md#branch-cuts-as-built-2026-12-17)).

## As built (2026-12-17)

Crate `crates/integration` (`verin-integration`), the operation `integrate(e, x, method=)`
declared in `crates/declarations/src/areas/integration.rs`, with generated Rust, C, and
Python bindings. Names are proposals (see [open questions](open-questions.md)).

**What it integrates.**

- *Polynomials* in `x` with coefficients free of `x`, including symbolic ones.
- *Powers* `c·xⁿ`: a numeric `n` gives the power rule (`n = -1` gives a logarithm), and a
  symbolic `n` gives `Piecewise((x^(n+1)/(n+1), n ≠ -1), otherwise=log(x))`.
- *Rational functions* over ℚ, and over ℚ(parameters) when the parameters appear
  polynomially:
  - Hermite reduction (Bronstein's quadratic version) gives the rational part.
  - Rothstein–Trager gives the logarithmic part. The resultant in `t` is computed by
    evaluating at `t = 0..n` and interpolating, then factored over the coefficient field. For
    each irreducible factor `q(t)`, the gcd in `K[t]/(q)[x]` gives the argument of the
    logarithm (Trager's form, so no algebraic numbers appear before the result is built).
  - The result is written by the degree of `q`:
    - degree 1: `c·log(v(x))`;
    - degree 2: two logarithms, or for real `x` with a conjugate pair of residues,
      `u·log(P² + w²B²) + v·Σ 2·arctan(…)` by Rioboo's LogToAtan, which has no spurious
      discontinuities;
    - degree ≥ 3 over ℚ: on complex inputs, one `α·log(s(α,x))` per root `α`.
      On real inputs, count the real roots by Sturm and use `α·log(|s(α,x)|)`
      for those. The remaining roots come in adjacent conjugate pairs. For
      `α = u + iv` in the upper half-plane, split `s(α,x) = A + iB` coefficient by
      coefficient using the two indexed roots and `to_root`. The pair contributes
      `u·log(A²+B²) + v·LogToAtan(A,B)`. Distinct residues have coprime monic gcds
      in the square-free denominator, so the norm is strictly positive for real `x`.
      Rioboo's polynomial Euclidean steps run over real algebraic coefficients,
      reducing sums exactly to detect cancellation. They avoid the artificial jumps
      of `2·arctan(A/B)` at real zeros of nonconstant `B`.
- *Sums* term by term. A term outside these classes stays `integral(term, x)` inside the sum,
  so the answer is partial and `is_complete()` is false.
- Anything else is `integral(f, x)` unevaluated. Its derivative in `x` is `f`.

**Domains.** A real `x` gives `log(|u|)`. A complex `x` gives `log(u)` with the guard its
derivative carries (`¬(u ∈ NonpositiveReals)`). Every value takes the guards of its
derivative. The default integrator also rechecks temporary nonzero guards on
the coordinate: it can drop them if the final guarded derivative is exactly
the integrand. Explicit `method="rubi"` keeps the original rule conditions
for replay. Derivative guard computation is skipped for values without
logarithms, non-integer powers, or calls.
Over ℚ with real `x`, the sign of a quadratic residue polynomial's discriminant chooses
between logarithms and arctangents. With real parameters it becomes a case split on
`w² > 0`.

**Case splits.** Working over ℚ(parameters), every inverted non-constant numerator is a
condition. Each irreducible factor `c` of a condition that can be solved linearly for a
parameter is substituted (`c = 0`) and the integrand integrated again as its own branch,
to depth 3. When `c = k p + r` is linear in a parameter `p` whose coefficient `k` is not a
number but is itself solved linearly, the branch `k = 0` (with `k` solved) comes first, then
`p = −r/k`, which then never divides by zero: `a d − b c` gives `d = 0`, then `a = b c/d`.
A special integrand that divides by an identically zero denominator is undefined for every
`x` and needs no branch, as when the substitution itself is undefined. The branches are, in
order: the specialized ones, the generic answer under
`c ≠ 0` for the unsolved conditions, and `otherwise=integral(f, x)` when some condition was
not solvable. Examples:

- `1/(a + b·x²)` gives the branches `b = 0`, `a = 0`, and the generic logarithms.
- `1/(x² + a)` for real `a` gives the branches `a = 0`, `-1/(4a) > 0` (logarithms), and the
  arctangent.

A residue polynomial of degree ≥ 3 over parameters is not handled; it gives the unevaluated
integral. A zero divisor met in `K[t]/(q)` refuses the extension and gives the unevaluated
integral, never a wrong answer.

**Methods.** `method="auto"` (default), `"power_rule"` (the power rule for each term only),
`"hermite"` (the rational algorithm only), `"risch"` (differential towers including the
rational base), and `"rubi"` (Rubi's rules that Lean certifies in the variable's domain, from
OpenSymbolicRules; proposed, see [OpenSymbolicRules and Rubi](osr.md)). `"auto"` runs the
algorithms first, then Rubi on the terms they leave unevaluated, keeping only a complete Rubi
answer. A single unresolved term gets the bounded real radical methods before Rubi
unless it has a direct rule shape, such as an affine radical or a bare reciprocal
square root. Any other string is an error that lists the methods.

**Certification.** Recording stores an `antiderivative` certificate `[f, x, F]`. Its checker
is the operation's `taylor_at_points` checker:

- First it tries an exact proof. It differentiates `F` (through `derivative`), rewrites
  `log(|u|)` as `log(u)` for real `u` on a real path **only in a constant linear
  combination** (the derivatives agree, not the values), and compares with `f` as rational
  functions (`same_rational_function`). Success gives `VerinProved`. This covers
  polynomials, rational logarithms and `ⅈ`. For a radical atom `r = a^(1/d)` with
  rational `a`, reduce the cross difference by `r^d = a`. This proves e.g. the
  real quartic `1/(x⁴ + 1)` exactly, including both logarithms and both arctangents.
- Otherwise it checks numerically: the Taylor jets of `F′` and `f` at sample points must
  agree, skipping points where `f` is undefined. Success gives `NumericallyChecked`. This
  covers `root(…)` values, symbolic `n`, and parameter branches.

**Lean.** `Verin.Rules.Integration` models an indefinite integral on a connected
open component as a primitive plus an arbitrary constant. `derivativeIntegral` is
cited when differentiating `integral(f, x)` in `x`. `integralRealPath` gives existence
for a continuous integrand by the fundamental theorem of calculus; `integralComplexDisk`
gives local primitives for holomorphic integrands on disks. Continuity alone does not
imply existence of a complex primitive, nor is a single global branch assumed.

The recorded certificate cites `antiderivativeCertificate` (on each such component,
continuous integrand, differentiable answer and equality of derivatives imply a
primitive unique up to a constant), and `antiderivativeLogAbs` for real `log(|u|)`
where `u ≠ 0`. These statements do not turn sampled checks into exact proofs.

**Speed** (instructions, Verin against stored symrs references):

| Workload | Verin | symrs | |
|---|---:|---:|---|
| `TimeIntegrationRisch02.time_doit[0]` (∫ 0) | 6,971 | 76,206 | 11× faster |
| `TimeIntegrationRisch02.time_doit_risch[0]` | 6,319 | 56,074 | 9× faster |
| `TimeIntegrationRisch03.time_doit[0]` (∫ 1) | 3,385 | 173,884 | 51× faster |
| `TimeIntegrationRisch03.time_doit_risch[0]` | 3,385 | 394,737 | 117× faster |
| `TimeManualIntegratePolynomial[0]` (degree 10) | 1,936,176 | 111,563,139 | 58× faster |
| `TimeManualIntegratePolynomial[1]` (degree 30) | 5,888,171 | 153,341,478 | 26× faster |
| `TimeManualIntegratePolynomial[2]` (degree 60) | 15,302,726 | 221,114,630 | 14× faster |
| `TimeManualIntegrateSymbolicQuadratic.time_rational_quadratic[0]` | 2,456,046 | 3,290,726 | 1.3× faster |

**Known gaps.**

- Higher-degree LogToReal requires rational residue polynomials and algebraic
  coefficients. Exhausting `to_root`'s elimination or precision budget leaves an
  unevaluated integral. Independent algebraic root atoms may still require sampling.
- `integral(f, x)` differentiated in a variable other than `x` is not simplified.
- There is no definite integration or general heuristic search.

## Rubi completion (2026-12-18)

The [3,384-row real sample](osr-proof-queue.md#what-was-counted), release,
two seconds, default depth 64. On `dee2467`, **266 complete, 3,086
incomplete, 32 Rubi timeouts**. This is integration, not Lean replay.

First blocker per incomplete problem, by top-level Rubi section. Take the
first unsolved summand after linearity; among alternatives use the furthest
stage reached, first reason there. Classify a held case or failed residual
before a rejected binding. For earlier failures cross-check the full 4,096
rules without executing them: prefer a missing proof when the only admissible
hits are refuted, then a missing power proof. A hit need not give a primitive.

| Section | No match | Data | Power | Reject | Unknown | Limit | Rebuild | Identity | Residual | Case | Total |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 Independent | 27 | 2 | 15 | 3 | 0 | 2 | 2 | 3 | 4 | 0 | 58 |
| 1 Algebraic | 87 | 105 | 477 | 16 | 45 | 39 | 0 | 142 | 153 | 28 | 1,092 |
| 2 Exp | 27 | 5 | 15 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 47 |
| 3 Log | 57 | 9 | 63 | 1 | 6 | 1 | 2 | 0 | 10 | 2 | 151 |
| 4 Trig | 561 | 49 | 183 | 129 | 46 | 0 | 47 | 0 | 60 | 7 | 1,082 |
| 5 Inverse trig | 44 | 28 | 59 | 15 | 10 | 0 | 0 | 0 | 23 | 1 | 180 |
| 6 Hyperbolic | 155 | 0 | 15 | 36 | 2 | 0 | 21 | 0 | 22 | 0 | 251 |
| 7 Inverse hyperbolic | 66 | 34 | 61 | 10 | 9 | 1 | 1 | 0 | 39 | 4 | 225 |
| **Total** | 1,024 | 232 | 888 | 210 | 118 | 43 | 73 | 145 | 311 | 42 | 3,086 |

- No match means no independent binding. Data: only unshipped real
  counterexamples. Power: noninteger or symbolic exponent without a proof
  for that rule (397 also pass the catalogue's other checks). Reject: 131
  false predicates, 77 parameters not known real, two incompatible regions.
- Unknown: 105 equalities (23 `a = 0`), nine integer memberships, two `≠`,
  two `>`. Limit: 42 exhausted AC searches, one work cutoff, none primarily
  depth. Rebuild: the pattern did not reconstruct; zero isolated replacement
  construction or simplification failures. Identity: scale-one substitution
  would repeat the question. Case: a parameter branch stayed unevaluated.
- Residual: retry the first failed child in its own coordinate with a fresh
  two seconds. `auto` finished 14 (ten repeated the parent); 297 stayed held.
  None of the 311 completed with the algorithm-only leg of `auto` in
  isolation. Calling those algorithms again is not the missing step.

Two bounded changes of coordinates now follow the last failed profile pass
on an unrestricted real symbol. Ordinary Laurent polynomials in the original
variable can be collected after the first pass to avoid deep recurrences. For `u = a + b xⁿ`, rewrite `xⁿ⁻¹ P(xⁿ) uᵖ dx`
as `P((u−a)/b) uᵖ du/(n b)`. Expand only the polynomial (degree ≤ 12),
then apply the existing power rules, including logarithmic cases. For a
common affine phase, collect at most 12 Laurent terms in sine and cosine
(or their hyperbolic pair) and solve the unit-phase residuals. Retain poles
before cancellation, split zero slopes and require positive bases for
fractional powers. These are native linearity and substitution steps, not
new OSR theorems. Child citations do not authorize whole-claim Lean replay.

`coverage_on_rubi_problems` before → after (same sample and limits):
**266 → 525 complete** (7.9% → 15.5%), 3,086 → 2,827 incomplete, 32 → 32
Rubi timeouts. All previous completions survived. Median / nearest-rank p95
among completions (integrate and force, not checking, rounded to 0.1 ms):
**2.0 / 66.3 → 2.1 / 41.6 ms**. Different mixes, not paired speedups.
The 259 gains were 126 trig, 98 algebraic, 33 hyperbolic and two independent.
All 525 passed differentiation (60 exact, 465 numerical; no refutations).
`auto` completed 354 → 580; the shared solver clock expired on 84 rows in
both runs, including timeouts in `auto` after Rubi had returned.

### Guarded normalization of remaining matches

After the ordinary rule profile and wave search fail, try exact circular
identities on the original integrand and match the result again. A tangent
becomes a sine/cosine ratio; the square-complement identities may factor a
common positive wave power first. For example, `cos(x)^3 - cos(x)^5`
becomes `cos(x)^3 sin(x)^2`. A tangent pole survives even when the
rewritten factor cancels. A successful match uses the existing certified
rule for the new spelling; the inner citation cannot authorize Lean replay
of the whole original claim. No fractional powers are distributed. The
normalizer leaves untouched subtrees in place.

For real noninteger powers the ordinary search is unchanged. A bounded
second pass offers neutral factors only to rules with a real Verin
extension, so two affine factors can match a proved three-factor recurrence
when the third exponent is zero. The retry skips roots with no eligible
extension by call shape and does not retry root instances that used no
new defaults. The rule's predicates and regions still apply. [Remaining real proof gaps](osr-proof-queue.md#remaining-algebraic-power-matches-after-the-completion-pass)
are not enabled.

Comparison against `9cc86dc9`, same 3,384 rows, release build,
two-second shared clock and depth 64. The earlier retry implementation
reported a 50.1 ms p95; the table shows the optimized implementation:

| Rubi outcome | Before | After |
|---|---:|---:|
| Complete | 525 | 529 |
| Incomplete | 2,827 | 2,823 |
| Rubi timeout | 32 | 32 |
| Complete, exact derivative | 60 | 60 |
| Complete, numerical derivative check | 465 | 469 |
| Refuted | 0 | 0 |
| Complete: median / nearest-rank p95 | 2.0 / 41.9 ms | 1.1 / 24.3 ms |

All previous completions survived by problem ID, including in `auto`
(580 → 583 complete, 84 shared-clock timeouts in both runs). Three gains
are trigonometric: 4.1.1.3 #22 (retain the pole of tangent to exponent
zero), 4.1.7 #38 (square complement), and 4.7.7 #890 (factor the common
cosine power). The algebraic gain is 1.1.1.2 #1080
(`sqrt(1+x)/(1-x)^(13/2)`), with one omitted neutral factor. The timings
are observed integration/force times for completions. A separate paired
profile of the slow tail (65 shared completions) found essentially flat
retired instructions on the earlier patch despite the wall-time variation.
With the optimized retry and numeric-identity fast path in the matcher,
all 65 used fewer instructions; the total fell 35.6%.

## Real radical coordinates and finite parameter cases

Automatic integration tries a real algebraic change of coordinate for a
single unresolved term before OSR search, apart from direct rule shapes such
as an affine radical or a bare reciprocal square root. When several terms
remain, OSR still gets the whole remainder first; if that fails, the terms
are tried separately. A positive root of a linear
fractional function is an invertible rational chart after raising it to
its degree. For a quadratic square root, an Euler chart gives both the
old coordinate and the radical as rational functions of the new one. A
known rational point is preferred. When the leading coefficient is
positive, a line of slope equal to its square root gives a chart at
infinity. Otherwise a known real point, for instance the vertex of a
downward conic with positive discriminant, may have an exact algebraic
height. Nondegeneracy and the needed signs must be decided. A bounded sequence of changes can
rationalize nested radicals. The inverse needs a nonzero determinant;
if the zero-determinant fraction is constant and nonpositive, the
positive-base chart already excludes that case. A determinant that may
vanish (`d` in `√(c + d x)`, `a d − b c` in `√((a + b x)/(c + d x))`) is
split on like the rational algorithm's coefficients: the chart's answer
holds where it is nonzero, and where it vanishes, solved for a parameter,
the radicand is a constant and the integrand is integrated again. Two
radicals of linear functions with exponents `p` and `r`, `p + r` an
integer, become one: `u^p v^r = R (u/v)^p v^(p+r)`, where `R` is constant
on every interval where `u v ≠ 0` (with principal powers,
`log(u/v) − log u + log v` is `2πi n` for an integer `n` that changes only
where `u` or `v` changes sign). The answer is `R` times the chart's answer
for the single radical, guarded by `u ≠ 0` and `v ≠ 0`, as for Rubi's
piecewise constant extraction. This reaches `∫ 1/(√(a + b x) √(c + d x))`.
When `u = k v` for some `k` free of `x` (`b c + b d x` and `c + d x`),
`u^p v^r = R k^p v^(p+r)` for any exponents: one radical of `v`, or
none.
In `auto`, the charts that need such a split and the merged radicals come
only with the changes of coordinates after Rubi's rules: before them, Rubi
keeps the integrands it reads directly and more cheaply.
The positive-base and
derivative guards survive pullback, and
an independent derivative check must accept the candidate. This is not a
general algebraic-function integrator and does not affect explicit method
selection. A complementary reduction needs no rational point on a
quadratic conic: write a bounded polynomial numerator in `z=Q'(x)`,
replace even powers using `z^2=4aQ+b^2-4ac`, and integrate odd terms
with `dQ = z dx`. For even terms a differentiated product reduces the
power of `Q` toward the reciprocal square root (or eliminates negative
powers). The reciprocal square root uses logarithms for an upward
quadratic and an arcsine for a downward one. Repeated roots, zero
quadratic coefficient, and zero linear coefficient have separate
branches. The result is checked with its real positive-base guard.

For a binomial differential `x^m (a+b x^n)^p` with bounded rational
exponents, put `u=x^n` and `q=(m+1)/n`. When `p` is integral, a power of
`u` clears the fractional exponent `q`. When `q` is integral, use a
root of `a+b u`; when `p+q` is integral, use a root of `a/u+b`. The
last two are inverse rational charts in the new coordinate. Use only a
positive-coordinate factorization, reflecting through the origin for
integer monomials where necessary. The rational primitive is pulled
back with its branch guards and independently differentiated. This is
a bounded elementary solver, not a non-elementarity test.

Paired trigonometric and hyperbolic integer powers also admit a reduction
with any structurally constant, provably nonzero affine slope. A real
circular half-angle chart is selected only if its missing point is
already a genuine pole. Try the four quarter-turns; rotating the sine
and cosine pair gives the other charts without rewriting the argument.

For rational expressions in real affine exponential modes with
commensurate rational slopes, choose their greatest common rate `λ`.
In `t=exp(λ x)>0` each mode becomes an integer power times an
independent coefficient `exp(offset)`, and the Jacobian is `1/(λ t)`.
Require a bounded rational function in `t` and check that no dependence
on `x` remains before solving it. Pull back by direct substitution;
no logarithmic inverse is used.

After ordinary OSR search and its existing coordinate retries, the real
inverse-hyperbolic composition families can use a checked move:
`arsinh(sinh(u))`, `sinh(arsinh(u))`, and `artanh(tanh(u))` lower to
`u` for real `u`. `arcosh(cosh(u))` lowers to `|u|`, so only a decided
sign or an even integer power permits reducing it to a signed power.
The ordinary elementary rules solve the lowered integral in the same
coordinate under the existing work limit. Require a complete primitive
checked against the original integrand, not the lowered expression;
do not carry over a rule replay or claim stronger evidence.

On finite paths, a parameter-only split can occur inside a sum or
product in the primitive, not just at the top level. Evaluate the two
endpoints in each branch only after checking continuity of both the
integrand and primitive under that branch's conditions. A branch that
still cannot be checked keeps the original definite integral. In
particular, a product of exponentials with opposite rates can use a
linear primitive when the two rates coincide; no division by their
difference is made in that case.

For a product or power with a transcendental coordinate `u`, the final
fallback can divide by `u'` and try the algorithms on the resulting
expression in `u`. It proceeds only after exact cancellation removes every
other occurrence of the old integration variable. Pullback retains the
construction guards, and the original integrand is checked against the
derivative of the result. If that fails, the integrand stays unevaluated.

For a polynomial times an exponential, sine, cosine, sinh, or cosh of
an affine phase, integration by parts lowers the polynomial degree.
The recurrence can use rational functions of the parameters as
coefficients. It divides by the phase slope only in the nonzero branch;
when the slope vanishes, the mode is a constant times the ordinary
polynomial primitive. The original integrand is checked by differentiation.

## Transcendental integration (2026-12-17)

`auto` and `risch` try a differential tower before falling back to linearity. For example,
`x*exp(x)` gives `(x−1) exp(x)`, `log(x)/x` gives `log(x)²/2` with the complex cut excluded,
and `1/(1+exp(x))` gives `x−log(1+exp(x))` on its guarded domain. `exp(a*x)` gives
`exp(a*x)/a` if `a ≠ 0`, otherwise `x exp(a*x)`. The latter is just `x` at `a=0`. Guards
on the generic answer do not restrict the zero-frequency branch.

### Field and reductions

`crates/integration/src/risch/` uses a rational base `K=ℚ(x)` and extends it by
transcendental monomials. At the first level, for nonconstant rational `u`:

- `t=exp(u)`, `Dt=h t`, `h=Du`. No nonzero integer multiple of `h` is a rational
  logarithmic derivative: it has a multiple finite pole or a nonzero polynomial part.
- `t=log(u)`, `Dt=h=Du/u`. A zero or pole of `u` gives a nonzero simple residue,
  impossible for a rational primitive.

These are the one-generator structure tests in characteristic zero, valid also over
algebraically closed constants. They exclude new constants and algebraic generators.
We do **not** treat arbitrary nested calls as independent variables. Exact differential
pullbacks can lower another level (e.g. `exp(exp(x)) exp(x)` and `log(log(x))/(x log(x))`).
Products of exponentials add exponents. Integer frequencies use powers of one generator;
we never split a principal logarithm. Constant factors and affine rates may be algebraic or
symbolic. Unknown zero rates use complete case splits. This is not factorization over a
general algebraic number field.

1. Cancel over `K`, divide out the polynomial part, and separate the principal part at
   the special exponential prime `t` by Bézout. All other factors are normal. Hermite
   reduction uses the formal derivative in `t` for multiplicities but **D**, including
   derivatives of coefficients, for eliminating repeated poles. The lower-field
   rational-primitive and limited logarithmic equations also reduce repeated
   poles first: only the square-free normal part supplies residue constraints.
2. For a high-degree square-free remainder `a/d`, first test whether any
   residue moves. On the roots of `d`, the derivation is `D − (Dd/∂ₜd)∂ₜ`.
   Apply it to `a/Dd`, clear the denominators (units modulo `d`), and
   reduce modulo `d`. A nonzero remainder proves that some residue is
   nonconstant without constructing a resultant. Otherwise, or at low
   degree, compute the monic normalization of `res_t(d, a−z Dd)`.
   Its coefficients must be constant. Factor over ℚ, then take gcds
   over the residue extensions as in the rational algorithm. For monic gcd `s`, the
   polynomial part of `Dlog s` is `deg(s) h` in the exponential case. Subtract the
   resulting trace contribution before integrating in the lower field.
3. Exponential Laurent coefficient `fⱼ`, `j ≠ 0`: solve `Dy+j h y=fⱼ` in `K`.
   A pole of `y` has strictly higher order on the left, so the denominator of `fⱼ`
   clears `y`. For a polynomial exponent, eliminate leading terms downwards. Otherwise
   the degree at infinity bounds a finite polynomial image problem (including resonance).
   Over the rational base, the cleared operator $vD+m$ has successive degree
   pivots except for at most one column: the leading coefficient on $x^j$
   is affine in $j$. Reduce that exceptional column once, then eliminate only
   nonzero terms of each right-hand side. The remainder is also a linear
   projection for equations with a free constant. High input degree does not
   require building all the intervening columns.
4. Logarithmic polynomial: in descending positive degrees `j`, solve
   `fⱼ−(j+1)h yⱼ₊₁ = Dv + c h`. Hermite reduction leaves a proper square-free part which
   must be a **constant** multiple of `h`. Put `yⱼ=v`, adding `c/(j+1)` to `yⱼ₊₁`.
   The final coefficient is integrated by the rational algorithm.

For a lower monomial `t`, an outer exponential passes the structure test
if the derivative of its exponent grows at `t=∞`, has an incompatible
finite pole, or lies outside the rational span of the preceding rates.
A logarithmic derivative has only simple normal poles and is regular at
the exponential special prime. A rational derivative that is also a
logarithmic derivative can therefore have no normal poles. At an
exponential level, subtract the rate of the corresponding Laurent
monomial. At a logarithmic level, subtract the rate of the linear term
of the primitive and clear its scalar denominator. This reduces the
adjunction test and the candidate resonances to an exact linear
system over `ℚ`.

When the RDE coefficient grows at infinity, clear finite denominators
and eliminate leading terms in `t`: multiplication by the coefficient
raises degree, unlike differentiation. At `t=0`, include the candidate
pole order from the parametrized logarithmic derivative equation in the
denominator bound. For a bounded coefficient, solve the leading equations
in the lower field. When only one mode can be homogeneous, visit the
occupied degrees in the remaining polynomial plus that homogeneous
pivot. The degree of the input itself is not a cutoff; the separate
limits on speculative resonance or pole order still apply. The at-most-one exponential resonance gives a
homogeneous coefficient that is a rational product of powers of earlier
exponentials or logarithm arguments; test fractional powers by exact
multiplicities. Keep the resonance constant until subsequent equations
determine it. At primitive infinity, a rational power of the logarithm
argument can remove a logarithmic-derivative term before descending.
If the leading exact rate lies in the span of earlier rates, reconstruct
the corresponding rational product of earlier generators or logarithm
arguments. When it exists, use it as a gauge to remove the entire
leading rate before solving the remaining polynomial equation. A span
match alone does not imply a rational gauge.
When the primitive argument's power is not rational on its own, test
it in the same product as the earlier factors. For example, the half
powers of `(x+1)(x+2)^2` and `x+1` combine to the rational gauge
`(x+1)(x+2)`. The test uses the exact factor multiplicities of the
combined product, not separate integer-exponent checks.
When the joint product is not rational, retain the shifted logarithmic
derivative. A normal pole can permit an extra denominator power only if
its scaled multiplicity is a positive integer. At an exponential special
prime or infinity, account for the logarithmic derivative of the
corresponding coefficient separately from the exact derivative.
At a primitive infinity, specialize the incoming argument to its leading
coefficient `b`. The exact part can also contribute a multiple of the
new primitive's defining logarithmic derivative. Collect both log rates
by clearing the scales' denominators: for example, `Dlog(a)/3−Dlog(b)/2`
becomes `Dlog(a²/b³)/6`. If the joint rate is a rational logarithmic
derivative, its homogeneous factor gauges away the entire degree-zero
term. Otherwise the leading coefficient equation is injective and the
combined shift descends to the coefficient field.
When the rate at primitive infinity vanishes, the `1/s` coefficient
adds `c degₛ(a) Ds` to an exact derivative, where `c Dlog(a)` is the
shift. The coefficient just below a candidate leading term can then
vanish if `deg(y) = −c degₛ(a)`. Include the corresponding nonnegative
integer numerator degree after clearing the denominator.
With a vanishing leading coefficient, intersect the affine space of
integration constants with the exact normal-residue equations of each
mode before descending further. If individual columns are obstructed
below the current level, descend with the whole affine family rather
than rejecting the columns separately. For a primitive lower monomial,
normal Hermite reduction leaves polynomial modes; solve their
coefficient equations recursively and substitute the surviving affine
constraints back into the original RDE. For an exponential over `ℚ(x)`,
after removing normal poles, the Laurent modes are independent. Reduce all
columns of each nonzero mode against the same rational RDE image, and
reduce the zero mode by rational Hermite reduction. A single set of
constants must annihilate the residuals in every mode. For independent
rational-argument exponential rates, recurse through lower fields: clear a
common denominator for the whole family, solve each descending coefficient
family, and compose its surviving constraints before studying the next
coefficient. Independence rules out hidden homogeneous modes both at
infinity and at the special prime. An exact rate that grows in the next
lower monomial also gives an injective polynomial equation at infinity:
its multiplication term has greater degree than the derivative term.
Include possible special-prime poles in the common denominator, then
project the columns and impose their residual constraints over the constants.
If the rate is instead bounded at exponential infinity, descending a
mode gives another affine RDE in the lower field. At the unique possible
resonance, divide by the leading homogeneous factor and solve an affine
primitive equation. Carry its extra integration constant through every
lower mode and impose the remaining constraints before returning a value.
If an exact rate tends to zero at primitive infinity, the same family can
use the descending primitive equations: a numerator degree beyond the
inhomogeneous bound would force a rational primitive of a nonzero multiple
of the monomial's derivative in the lower field. Include the possible
constant mode of the solution before clearing denominators. At a nonzero
bounded rate, limited integration separates the coefficient of the current
logarithmic derivative from the exact lower rate. If a rational factor
absorbs that coefficient, change variables in every column together. For
a remaining injective exact lower rate, every numerator mode solves the
same lower differential operator with its own affine right-hand side.
A fractional logarithmic derivative that has no rational factor descends
with the affine family. Use the log argument to bound every extra normal
or special-prime pole, test resonances with the shifted rate, and carry
the shift of its leading coefficient into the lower equations. At
primitive infinity with a vanishing rate, the shift also contributes a
possible extra numerator degree.
The zero Laurent mode uses the affine rational primitive equations, first
imposing any normal-pole constraints.
Over `ℚ(x)`, a simple pole of the RDE
coefficient can permit an extra denominator factor: its residue must be
a positive integer, found by the residue resultant. A `1/x` term at
infinity can also allow one extra leading mode. Both bounds include the
candidates before the cleared polynomial equation is solved. In a nested
exponential, the resonance search admits large degrees and pole orders
already supported by the cleared input, including one neighboring mode
that can be hidden by leading-term cancellation. Speculative modes far
beyond that range are still capped.

An outer logarithm can be adjoined if its argument has a zero or pole on a lower
normal prime, or if a recursive primitive test proves its logarithmic derivative
is not exact in the lower field. In limited integration, normal simple-pole
parts after Hermite reduction impose linear constraints on the scalar multiples
of the logarithmic derivatives. If a logarithmic derivative has no normal pole
at this level, keep its undetermined scalar when descending the constant mode.
At a primitive level the free coefficient of the linear monomial adds one
more logarithmic derivative to that system. The constant mode of
`Dlog(a·exp(u))` can descend as `Dlog(a)+Du`. Reduce the exact derivative
parts of both the target and the rate columns before comparing residues,
then subtract the corresponding multiples of their primitives. Reduce
these constraints jointly before testing for a **rational** primitive
over `ℚ(x)`.
Rational-argument generators can be adjoined in
order if their rates within each family are linearly independent over
`ℚ`. Composed arguments can then refer to multiple earlier generators.
For an RDE whose rate is a rational derivative independent of the earlier
exponential rates, the degree-by-degree equation descends recursively
without resonance. Rational linear dependencies among rational
exponential arguments can be eliminated by choosing a basis and replacing
each exponential by integer powers of scaled basis exponentials. The same
reduction applies to outer exponential arguments that are rational
expressions in lower generators. A formal rational identity suffices for
this substitution; the resulting field must still pass the differential
adjunction tests before returning a decision. For
rational arguments with a proved positive real branch, use dependencies
between logarithmic derivatives to propose a multiplicative relation.
Verify that relation exactly, including its constant factor, before
substituting rational linear combinations of the basis logarithms. If the
branch is unknown or an additive logarithmic constant would be required,
this normalization declines. The same test works over lower generators:
apply all formal logarithmic partial derivatives to propose a relation,
then verify the multiplicative identity of the rational arguments and
prove positivity in the original expressions. A single relation can mix
composed and rational-argument logarithms: the formal lower field includes
the base variable as well as the lower generators.

Exponential argument relations likewise mix rational and composed heads.
For example, compare `x+exp(x²)`, `exp(x²)`, and `x` as formal rational
functions over the common lower field to identify the exact product
identity. Prefer rational-argument heads in the basis so their replacements
do not introduce taller towers. A head used inside another argument is
not rewritten by this pass; readmission still checks the new field.

For an exponential generator with an integer linear term $n\log(a)$
in its exponent, proved positivity of $a$ allows extracting the lower-field
factor $a^n$ before readmission. This can identify generators whose
arguments are not linearly dependent but whose exponentials have a
rational ratio. No fractional powers or unproved logarithm branches are
used by this normalization.

For constant algebraic residues of higher degree, the fields below the
top generator can occur in the logarithm arguments. If a global real
arctangent conversion is not available, a conjugate pair is represented
by twice the real part of its principal-log term, explicitly guarded off
the logarithm's cut. This is a local primitive, not permission to evaluate
a definite integral across a branch crossing.

### Trigonometric and hyperbolic functions

Write `z=exp(j u)` where `j=ⅈ` or `1`. Keep `C=(z+1/z)/2`, `S=(z−1/z)/(2j)` paired for
polynomial modes, products and integer harmonics. The cyclic equation diagonalizes at
`a±jb` for an exponential rate `a` and wave frequency `b`; a zero eigenvalue takes the
ordinary polynomial primitive. Laurent powers of `S,C` reduce by differentiating products.
For rational functions the coordinate `(z−1)/(j(z+1))` gives a rational differential over ℚ.
On real paths write it as `S/(1+C)`. Do not introduce half-angle jumps on regular real
periods: the circular chart needs an existing pole at the omitted point. For a regular
linear denominator `D=a+b cos u+c sin u`, use instead
`(u−2 arctan((b sin u−c cos u)/(D+Δ)))/Δ`, with `Δ²=a²−b²−c²>0` and `Δ` of the sign of `a`.
`D+Δ` never vanishes. The double-root case uses a rational primitive.

The independent derivative checker can normalize tangent quotients, exponential sums and
integer multiples, use `C²=1+j²S²`, and retry in Euler coordinates. No sampled agreement is
promoted to exact evidence. The new workloads require both a complete result and an exact
check after timing, since a held integral also differentiates back.

A power with a variable exponent and a proved positive base also admits
`b^w = exp(w log(b))` as a tower coordinate. This is a fallback: it does
not change ordinary rational powers or assume an unknown base is positive.
A pulled-back exponential differential may have a constant multiplier
outside the rational coefficient field, as in `2^log(x)/x` with multiplier
`1/log(2)` and the usual domain of `log(x)`.

On the real domain, a single absolute logarithm of a nonconstant rational
function `u` can be admitted as a primitive generator with derivative
`u′/u`. The construction retains the original logarithm and excludes the
zeros of `u`. For a polynomial times a single logarithm with rational
argument over parameters, integration by parts instead passes its rational
remainder to the parameter-aware rational integrator. An incomplete
parameter split is not a proof that the logarithmic mode is non-elementary.

For a single exponential mode with rational argument, the rational Risch
differential equation also works over a field generated by one certified
constant. This includes `pi`, `E`, and (by Hermite–Lindemann) exponentials
of nonzero rationals and logarithms of positive rationals other than one.
Rational powers of nonzero rationals and selected
`root` values use an irreducible rational modulus when one can be identified
within the degree limit. Reduction in this field precedes any degree or
nonzero deduction, so algebraic coefficient cancellations affect the bound.
The derivative of the argument has no simple poles. At infinity it either has a
polynomial part or vanishes at least as $1/x^2$. In the latter case the reduction
also considers the numerator degree that can cancel against differentiation
of the clearing denominator. This does not assume algebraic independence of
multiple constants.

A mixed algebraic/transcendental differential can use the principal
$n$-th root of a composite exponential or logarithmic coordinate $u$.
Divide the integrand by $u'$ and substitute $u=t^n$ into the quotient,
with matching fractional powers replaced by integer powers of $t$.
Multiply by the Jacobian $n t^{n-1}$ and require a rational differential
in $t$ alone. Pull its primitive back directly, retaining the derivative
and cancellation guards. For example, $(1+\exp x)/\sqrt{x+\exp x}$
returns $2\sqrt{x+\exp x}$. This is a pullback, not an admission test
or a non-elementarity decision for general algebraic extensions.

### Non-elementarity

An unevaluated result says nothing by itself. On supported tower extensions,
a nonconstant residue polynomial, a failed limited integral, or a
nonzero remainder in the bounded Risch differential equation provides an exact
obstruction. In Python inspect `result.incomplete_parts()[0].attempts` for an
`Attempt` with `method == "risch"`, `outcome == "not elementary"`, and the
obstruction in `reason`. This is search information, not a derivation `Step`.
An unsupported extension or cutoff does not produce a negative attempt. Inspecting
an indefinite held integral replays the obstruction test, independent of the
original integration method and without trusting a diagnostic embedded in
saved data. The query obeys its own call budget.

When recording, certain recognized obstructions additionally put the legacy
`not_elementary` certificate **before** the ordinary `antiderivative` step. It claims
that `f` has no elementary primitive as a differential-field element, not that no special
function or local analytic primitive exists. The claim is `(f,x)`; the v1 payload starts
`[f,x,t,U,V,A,D]`, polynomials encoded as tuples of rational coefficients in ascending
powers. `t=exp(U/V)` or `log(U/V)`. The independent checker reconstructs the input identity
and checks one of the following over exact polynomials. These are diagnostics:
the obstruction checker is not extracted and returns `inconclusive` on success.

- **One more tuple `b`**: `f=(A/D)t`, exponential, `p=U/V` polynomial. Liouville forces
  `y′+p′y=A/D`: logarithmic derivatives have no positive powers at infinity in `t`.
  A rational solution has `y=b/D` for some polynomial `b`. The supplied `b` leaves
  `AD−Db′−(p′D−D′)b` nonzero of degree below `deg(p′D)`. No nonzero correction can have
  such low degree. Examples: `exp(−x²)`, `x² exp(x²)`, `exp(x)/x`.
- **No extra tuple**: `f=(A/D)t`, logarithmic, `A/D` proper with square-free denominator.
  Limited integration would require `A/D` proportional to `Dt` (their difference cannot
  be a nonzero rational derivative). The checker refutes proportionality, e.g. for
  `log(x)/(1+x)`.
- **Two more tuples `P,Q`**: `f=(A/D)/(t−r)`, `r=P/Q`. The normal simple pole has
  residue `(A/D)/(Dt|ₜ₌ᵣ−Dr)`. A nonzero denominator and nonconstant quotient contradict
  Liouville. Examples: `1/log(x)` and `1/(x+exp(x))`.

The search deductions above use exact field arithmetic; the legacy checker does not
certify the negative implication. Formalizing it would
require Liouville's theorem for elementary extensions with algebraically closed constants,
trace/norm descent, the monomial structure tests, and the pole and degree arguments above.
The existing Lean citations are for the **positive derivative claim only**. Unrecognized
shapes, unsupported extensions, and resource cutoffs can leave a held integral without negative evidence. A second, uniform algorithm for towers with
tangents and arctangents decides more, such as `exp(sin(x))`; see
[completing the Risch algorithm](risch-completion.md) (proposed).
