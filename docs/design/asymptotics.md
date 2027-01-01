# Asymptotic expansions

**Proposed; nothing here is approved.** The Rust code is built and tested, as
[Checks](#checks) says. No operation is registered, so users see it only
through [`limit`](limits.md#methods), which asks it where its own methods find
no answer; the Python surface below is a proposal.

## What it does

| Question | Engine function | Answers |
|---|---|---|
| The terms of `f` near a point, also past all powers | `asymptotics::asymptotic_expansion` | terms, a remainder, conditions, a certificate; or a reason |
| Limits superior and inferior | `asymptotics::oscillation::limit_points` | both, with angles of two sequences; or a reason |
| The limit in several variables | `multivariable_limit::multivariable_limit` | a limit with a bound, no limit with two paths, or a reason |
| `∫ exp(-λ·p(t))·q(t) dt` for large `λ` | `asymptotics::integrals::integral_expansion` | terms, a remainder, a certificate; or a reason |

The first two are also the last fallback of [`limit`](limits.md#methods), with
a smaller work limit.

## Proposed Python surface

```python
x = Symbol("x", domain=Reals)

expansion = gamma_function(x + 1/S(2)).asymptotic_expansion(x, to=infinity, terms=3)
expansion.terms        # a list of expressions, from the largest
expansion.remainder    # BigO(...), LittleO(...), or 0
expansion.scale        # the comparable functions, from the slowest
expansion.conditions

(sin(x) + cos(x)).limit_superior(x, to=infinity)   # √2
(sin(x) + cos(x)).limit_inferior(x, to=infinity)   # -√2

(x**2*y/(x**2 + y**2)).limit({x: 0, y: 0})         # 0
(x*y/(x**2 + y**2)).limit({x: 0, y: 0})            # no_limit(..., different_paths(...))
```

An expansion at a finite point needs `side="right"` or `side="left"`. What is
undecided stays an unevaluated call with `is_complete()` false, as for
`limit`. Integrals with a parameter have no proposed name yet.

## Expansions in a scale

An *asymptotic basis* is a list `b₁, …, bₙ` of positive functions tending to
`∞` with `log bᵢ = o(log bᵢ₊₁)`, here `…, log log y, log y, y` and the
`exp(h)` that the input needs. Products of rational powers of them are
ordered by their exponents from the fastest down. The point is moved to
`y → +∞`.

1. **Reading** (`read.rs`). Each part must be defined near the point: a
   denominator has a nonzero leading coefficient, the argument of a logarithm
   or a fractional power a positive one. `exp(u)` with `u → ±∞` becomes a
   power of a scale element times `exp` of something bounded. Logarithms are
   taken out of `u` first. If what is left still grows, the reading stops:
   in `exp(log(x)/2 + …)` a part read as bounded would give a wrong limit.
2. **Expansion** (`engine.rs`, `level.rs`, `flat.rs`). In the fastest element
   first, with coefficients that are exact functions of the slower ones. That
   exactness shows terms past all powers: in
   `exp(x)·(exp(1/x - exp(-x)) - exp(1/x))` the two large parts cancel
   exactly, and `-1 - 1/x - 1/(2x²) + O(1/x³)` is left.
3. **Special functions** (`special.rs`, `tails.rs`). Each is an exact
   exp-log expression in a *tail* with a known Poincaré series, so equal
   tails cancel exactly. `Γ(u + n)` and `Γ(u)` share one tail for an integer
   `n`.

Sources: D. Richardson, B. Salvy, J. Shackell, and J. van der Hoeven,
*Asymptotic expansions of exp-log functions* (ISSAC 1996); D. Gruntz, *On
computing limits in a symbolic manipulation system* (1996); J. van der Hoeven,
*Transseries and Real Differential Algebra* (2006). No code was taken from
another system.

### Special functions

| Function | Direction | Source (DLMF) | Sector |
|---|---|---|---|
| `log Γ`, `Γ` | `+∞` | 5.11.1 | `\|arg z\| < π` |
| `ψ`, `ψ⁽ᵐ⁾` (`m ≤ 40`) | `+∞` | 5.11.2, 5.15.9 | `\|arg z\| < π` |
| `erf`, `erfc` | `±∞` | 7.12.1 | `\|arg ±z\| < 3π/4` |
| `erfi` | `±∞` | 7.12.1, 7.5.1 | real axis |
| `Ei`, `li`, `Shi`, `Chi` | `±∞`; `li`, `Chi` only `+∞` | 6.12.1, 6.12.2 | real axis |
| `I_ν`, `K_ν` | `+∞` | 10.40.1, 10.40.2 | `π/2`, `3π/2` |
| `Ai`, `Bi` | `+∞` | 9.7.5, 9.7.7 | `π`, `π/3` |
| `J_ν`, `Y_ν` | `+∞`, as waves | 10.17.3, 10.17.4 | real axis |
| `Ai`, `Bi` | `-∞`, as waves | 9.7.9, 9.7.11 | real axis |
| `Si`, `Ci` | `±∞`; `Ci` only `+∞`, as waves | 6.12.3, 6.12.4 | real axis |
| `W₀` at `+∞`, `W₋₁` at `0⁻` | | 4.13.10, 4.13.11 | real axis |

The sector is recorded with the answer. Arguments are read along the reals
only.

### Zero tests

Dividing by a leading coefficient that is zero in disguise makes every later
term wrong. There is no known decision procedure for exp-log constants
without Schanuel's conjecture, so a test has four outcomes: zero (a canonical,
expanded, or canceled form is 0), nonzero (facts, or an enclosure that
excludes 0), nonzero under a condition on a parameter, and unknown. The
enclosure comes first, since the exact forms of a large constant are costly. Unknown
stops the computation. A coefficient that is only listed, not divided by, may
be zero: the statement stays true.

### The certificate

`check.rs` reads the function again in plain truncated sums of monomials,
without the nested series, the search for a scale, or retries. It returns
`Holds`, `Fails`, or `NotCovered`. It covers exp-log functions; it doesn't
cover special functions or cancellation past all powers, and says so. A
leading coefficient that may vanish, or a parameter with a restricted domain,
needs a condition in the certificate. Expansions of integrals are checked up
to their coefficients `cₖ`; the terms written from them are not compared.

## Oscillation

A real function is read as `G + Σ (Aⱼ·cos φⱼ + Bⱼ·sin φⱼ)`, where `G`, the
amplitudes, and the phases `φⱼ → ∞` don't oscillate.

- All amplitudes tend to 0: the limit is that of `G`.
- One wave, or phases of different growth, with limits `g`, `aⱼ`, `bⱼ`: the
  limits superior and inferior are `g ± Σ √(aⱼ² + bⱼ²)`. Different growth of
  the phases gives different growth of their derivatives (M. Rosenlicht,
  *Hardy fields*, 1983), so all angles can be reached at once.
- Unbounded amplitudes: the same after division by the largest monomial.

The function must be real near the point: by its facts, or because every
constant in the part that doesn't oscillate and in the amplitudes is real.
Waves of an argument that may be complex are refused. With parameters,
`a·sin(x) + b·cos(x)` has one condition, `a² + b² ≠ 0`.

Waves of the same growth (`sin(x) + sin(2x)`, `sin(x) + sin(√2·x)`) are
undecided. So are oscillating denominators.

`verify` checks the angles and the two sums. It trusts the limits of the
amplitudes and the growth of the phases.

## Limits in several variables

For quotients of polynomials with rational coefficients, in up to six real
variables, at a rational point.

- **A limit exists.** With even powers `kᵢ` and scales `λᵢ`, weighted
  arithmetic and geometric means show `|Q| ≥ μ·Σ (xᵢ/λᵢ)^kᵢ` near the point,
  `μ > 0`. If every term of `P - L·Q` has weight `Σ αᵢ/kᵢ > 1`, then
  `P/Q → L`.
- **None exists.** Two polynomial paths with different limits, from a search
  of at most 3,000.
- **Otherwise incomplete**, such as
  `x⁴y⁴/(x²y² + (x² + y²)³)`, which tends to 0.

Both certificates are checked from the expression alone. A limit at a pole is
claimed for real variables only, and nonexistence only for variables that take
all real values: `x·y/(x + y) → 0` for positive `x` and `y`.

## Integrals with a large parameter

Laplace's method, with Watson's lemma as the case `p(t) = t` (G. N. Watson,
1918; A. Erdélyi, *Asymptotic Expansions*, 1956, section 2.4; F. W. J. Olver,
*Asymptotics and Special Functions*, 1974, chapter 3; DLMF 2.3.15). `p` is a
polynomial over the rationals, and `q` a quotient of polynomials times
fractional powers of polynomials.

Checked, and not assumed: the minimum of `p` is rational and taken once
(Sturm's theorem on `(p(t₀ ± s) - p(t₀))/sᵐ`), `q` has no pole on the closed
interval, and its powers are integrable at both ends. The coefficients are
checked by substituting the series back.

## Lean

None of this is proved. The code names the Mathlib theorems each step would
use. Missing are the induction over a scale, Poincaré series of the special
functions, Watson's lemma, and the change of variables in Laplace's method.
Since no theorem states them, the two searches in `limit` cite nothing, and
their certificate lists no rule at all. The certificate checker reads such an
answer as unsupported, never as proved.

`verify` of an integral covers the hypotheses and the coefficients `cₖ`, and
says nothing about the written terms or the remainder. `check.rs` and the
`verify` functions are Rust code that recomputes an answer, not proofs.

## Checks

In the tests: known expansions and limits, each refusal, the conditions on
parameters, and changed certificates, which must fail. Beyond them, random
inputs were compared with values at high precision outside Verin:

- limits that only the new searches decide, with exp-log and special functions
  and with waves, at several arguments up to `10²⁵`, or against the stated
  bounds;
- remainders of expansions at `∞` and at `0⁺`, by the size of the error over
  the remainder at three arguments;
- integrals, against quadrature at two values of `λ`, and limits in two
  variables along 12 families of paths;
- answers of `limit` with and without the new searches: none that was decided
  before changed.

The coefficients of all tails but `sin`, `cos`, and `arctan`, and of the
Lambert series, were also checked on their own.

## Limits

- Exponentials of one class need a rational ratio: `3^x` with `5^x` is
  refused. So is `x^√2`, for the same reason.
- Growth may not depend on a parameter's sign; `limit` splits cases instead.
- A special function of an argument with parts of different speed
  (`log Γ(x + exp(-x))`) is refused.
- Lambert's function and the special functions at finite limits of their
  argument are refused, except `arctan` and the hyperbolic functions.
- A logarithm at a finite point from the right is written `log(1/x)`, because
  the scale element must tend to `+∞`.
- At most 100 terms, 16 scale elements, five iterated logarithms, and a fixed
  work limit per expansion.
- In several variables, a point that a variable can't approach in its declared
  domain is refused.

## Open choices

| Choice | Recommendation |
|---|---|
| Keep the new fallback inside `limit` before its rules are proved | Yes: undecided limits become answers, and nothing claims that they are proved |
| Name of the expansion operation | `asymptotic_expansion`; `series_expansion` stays for power series |
| `limit_superior` and `limit_inferior`, or one operation that returns both | Two operations; both come from one computation |
| Several variables in `limit` with a mapping, or a separate name | A mapping: the concept is the same |
| Write `-log(x)` for `log(1/x)` at `0⁺` in results | Yes, at the surface, where `x > 0` is known on the path |
| Show the sector of a special function's series | Only in the evidence |
