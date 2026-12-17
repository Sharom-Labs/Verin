# Integration and the operation framework

Approved decisions, 2026-12-17. Open items are in [open questions](open-questions.md).

## Order

`integrate` is built first, and the shared framework for `simplify`, `solve`, and
`integrate` (methods, steps, evidence) is built through it. `solve` comes second, `simplify`
last.

Why `integrate` first: every antiderivative is certified the same way whatever method found
it (differentiate and compare, through `derivative` and the `taylor_at_points` checker); the
result is one expression plus conditions; the first algorithms (polynomials, rational
functions by Hermite reduction and Lazard–Rioboo–Trager) use machinery Cedar already has.

## When no method succeeds

`integrate` returns the integral **unevaluated**: an integral value that can still be
differentiated (`e.integrate.lazy(x).derivative(x)` gives `e`, as in
[evaluation and laziness](evaluation-and-laziness.md)), evaluated numerically, or retried. It
does not raise.

## Answers that depend on parameters, and partial answers (approved 2026-12-17)

`integrate` returns a **complete case split**: a piecewise value whose branches cover every
input. `∫ xⁿ dx` is `log(x)` for `n = -1` and `x^(n+1)/(n+1)` otherwise.

A case Cedar can't solve is a branch whose value is the **unevaluated integral** itself:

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

Piecewise values are part of the bones (they are mentioned by guards in
[construction and conditions](construction-and-conditions.md) but not yet built).

## Following the variable's domain (approved 2026-12-17)

Antiderivatives follow the variable's domain; ignoring it is a correctness bug. `∫ 1/x dx` is
`log(|x|)` for a real `x` and `log(x)` for a complex `x` (Cedar's default). Whether formulas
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

Crate `crates/integration` (`cedar-integration`), the operation `integrate(e, x, method=)`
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
derivative, so an antiderivative holds exactly where its derivative is the integrand. The
guard computation is skipped for values without logarithms, non-integer powers, or calls.
Over ℚ with real `x`, the sign of a quadratic residue polynomial's discriminant chooses
between logarithms and arctangents. With real parameters it becomes a case split on
`w² > 0`.

**Case splits.** Working over ℚ(parameters), every inverted non-constant numerator is a
condition. Each irreducible factor `c` of a condition that can be solved linearly for a
parameter is substituted (`c = 0`) and the integrand integrated again as its own branch,
to depth 3. The branches are, in order: the specialized ones, the generic answer under
`c ≠ 0` for the unsolved conditions, and `otherwise=integral(f, x)` when some condition was
not solvable. Examples:

- `1/(a + b·x²)` gives the branches `b = 0`, `a = 0`, and the generic logarithms.
- `1/(x² + a)` for real `a` gives the branches `a = 0`, `-1/(4a) > 0` (logarithms), and the
  arctangent.

A residue polynomial of degree ≥ 3 over parameters is not handled; it gives the unevaluated
integral. A zero divisor met in `K[t]/(q)` refuses the extension and gives the unevaluated
integral, never a wrong answer.

**Methods.** `method="auto"` (default), `"power_rule"` (the power rule for each term only),
and `"hermite"` (the rational algorithm only). Any other string is an error that lists the
methods.

**Certification.** Recording stores an `antiderivative` certificate `[f, x, F]`. Its checker
is the operation's `taylor_at_points` checker:

- First it tries an exact proof. It differentiates `F` (through `derivative`), rewrites
  `log(|u|)` as `log(u)` for real `u` on a real path, and compares with `f` as rational
  functions (`same_rational_function`). Success gives `CedarProved`. This covers
  polynomials, rational logarithms and `ⅈ`. For a radical atom `r = a^(1/d)` with
  rational `a`, reduce the cross difference by `r^d = a`. This proves e.g. the
  real quartic `1/(x⁴ + 1)` exactly, including both logarithms and both arctangents.
- Otherwise it checks numerically: the Taylor jets of `F′` and `f` at sample points must
  agree, skipping points where `f` is undefined. Success gives `NumericallyChecked`. This
  covers `root(…)` values, symbolic `n`, and parameter branches.

**Lean.** `Cedar.Rules.Integration` models an indefinite integral on a connected
open component as a primitive plus an arbitrary constant. `derivativeIntegral` is
cited when differentiating `integral(f, x)` in `x`. `integralRealPath` gives existence
for a continuous integrand by the fundamental theorem of calculus; `integralComplexDisk`
gives local primitives for holomorphic integrands on disks. Continuity alone does not
imply existence of a complex primitive, nor is a single global branch assumed.

The recorded certificate cites `antiderivativeCertificate` (on each such component,
continuous integrand, differentiable answer and equality of derivatives imply a
primitive unique up to a constant), and `antiderivativeLogAbs` for real `log(|u|)`
where `u ≠ 0`. These statements do not turn sampled checks into exact proofs.

**Speed** (instructions, Cedar against stored symrs references):

| Workload | Cedar | symrs | |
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
- There is no definite integration, no transcendental Risch, and no heuristics.
