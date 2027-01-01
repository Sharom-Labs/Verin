# Completing the Risch algorithm for transcendental functions

**Proposed.** The code described under [What is written](#what-is-written) has
not been compiled or run yet. Every integral on this page was worked out by
hand and is marked as not run by that statement. The existing algorithm is
described in [integration](integration.md#transcendental-integration-2026-12-17).

The standard is Bronstein, *Symbolic Integration I*, chapters 5 to 9, for
towers `ℚ(x)(t₁)…(tₙ)` of logarithms, arctangents, exponentials, and tangents.
An integrand in such a tower has one of two answers: an antiderivative, or a
proof that no elementary one exists. Everything else is a gap.

## Gap table

"Before" is the code before this work. The FriCAS column comes from reading
its source (`src/algebra`, BSD 3-clause license), not from running it. `t` is
the top monomial, `K` the field below it, and `D` the derivation.

| Part | Before: does | Before: refuses | FriCAS | An integral that shows it | Now |
|---|---|---|---|---|---|
| Canonical representation | polynomial, pole at `t = 0` of an exponential, normal part | the special prime `t² + 1` of a tangent | `split` and `decompose` for any monomial, but no tangent reaches them | `∫ sin(x)/x`: with `t = tan(x/2)`, `2t/(x(1+t²))` has only a special pole | written |
| Splitting factorization | implicit: `t` is the only special prime | `t² + 1` | general | as above | written (the special primes of the three kinds are known, so no gcd is needed) |
| Hermite reduction | general derivation | a polynomial part of degree above 0 left by a tangent | general | `∫ x/sin(x)²` = `−x cot x + log│sin x│` | written |
| Residue criterion | constant residues factored over ℚ | the trace of a nonlinear monomial | factors over the algebraic closure | `∫ 1/(x + tan x)`: the residue `1/(1 + D t)` at `t = −x` is `1/(2 + x²)`, not constant | written |
| Primitive case | logarithms with rational arguments, and nested ones | arctangents and inverse hyperbolic tangents | any kernel marked primitive, and polylogarithms beyond elementary answers | `∫ x arctan x` = `((x²+1) arctan x − x)/2`; `∫ arctan(x)²` is not elementary | written |
| Hyperexponential case | towers of exponentials and logarithms | coefficients with a tangent | general, through complex exponentials | `∫ (1 + x cos x) exp(sin x)` = `x exp(sin x)` | written |
| Hypertangent case | rational functions of `sin u`, `cos u` with constant coefficients and constant `u′`; one wave times a polynomial | all else: `x tan(x)²`, `x/cos(x)²`, `exp(x) tan(x)` | none: tangents become complex exponentials (`goComplex?` in `integrat.spad`), and the answer is made real afterwards | `∫ x tan(x)²` = `x tan x + log│cos x│ − x²/2`; `∫ x tan x` is not elementary | written |
| Risch equation: poles | normal poles by residues; the pole at `t = 0` by rates | a residue bound over a tower with a tangent | same bounds | `∫ exp(x) sin x` = `exp(x)(sin x − cos x)/2` needs a pole at `t² + 1` | written |
| Risch equation: degrees | all cases for exact rates; several shifted-rate cases by gauges | combinations that end in `Limit` | the same cases; a logarithmic derivative in the primitive cancellation case stops with `error "need transform and call ext"` (`intpar.spad`) | `Dy + y/x = g` over `ℚ(x)(log x)`: `1/x` is `Dx/x`, so `y = z/x` and the degree of `z` is bounded by limited integration | written |
| Cancellation, primitive and exponential | descent, one affine family per special case | an affine family with a normal pole left, two obstructed columns | recursion on the parametric problem | as above | written: one descent for all cases |
| Cancellation, tangent, and the coupled system | none | all | none: not needed after the complex change | `∫ exp(x) sin x`: modulo `t² + 1`, `q′ + (1 − ⅈ)q = 2ⅈ` has `q = ⅈ − 1` | written, as one equation over `K(ⅈ)` |
| Parametric Risch equation | inside the descent only | as a problem of its own | general (`param_rde`) | `∫ (log(cos x) − x tan x)` = `x log(cos x)` | written |
| Limited integration | rates from logarithms | rates from arctangents and tangents | `extendedint` | `∫ arctan(x)/(1+x²)` = `arctan(x)²/2` | written: the parametric equation with coefficient 0 |
| Parametric logarithmic derivative | exact rates and shifted ones, as separate cases | towers with a tangent | `logextint` | `exp(x) tan(x)` needs `1 + 2ⅈn ≠ −Dz/z` over `ℚ(ⅈ)(x)` | written: necessary conditions, place by place |
| Structure theorem | exponentials and logarithms, in several partial normal forms | tangents, arctangents | linear relations over ℚ; the source notes that it "may miss some relations" without Schanuel's conjecture, and stops on a "Hidden constant" | `exp(x) tan(x)`, not elementary, needs `x` and `ⅈx` independent | written for admission; rewriting of dependent generators stays partial |
| What a refusal says | an exact obstruction, or nothing | | an unevaluated integral in both cases, so a user can't tell a proof from a limit | `∫ exp(sin x)` is not elementary | written |
| Parameters in the constants | single affine or monomial modes, with case splits | any other tower over `ℚ(a, …)` | treated as transcendental constants, without conditions | `∫ x exp(a x)/(1 + a x)²` = `exp(a x)/(a²(1 + a x))` if `a ≠ 0`, `x²/2` if `a = 0` | **open** |
| Algebraic constants | one certified constant in one exponential | towers over `ℚ(√2)`, `ℚ(π)` | expressions as constants | `∫ x tan(√2 x)²` | **open** |
| Algebraic generators | pullbacks only | the rest | Trager's algorithm for a pure algebraic function; mixed towers partly ("unimplemented" errors) | `∫ exp(x)/√(1 + exp x + x)` | out of scope, see below |

## What is written

`crates/integration/src/risch/general/` is a second, uniform algorithm. It runs
only where the existing one gives no answer.

- `scalars.rs`: what the algorithms need of a coefficient field, for `K` and for
  `K(ⅈ)`, and the change of coordinates between them.
- `linear.rs`: linear relations over ℚ, and integer roots of residue polynomials.
- `tower.rs`: generators of three kinds, the derivation, canonical
  representation, and the independence test.
- `bounds.rs`: poles and degrees of a solution.
- `equation.rs`: all solutions of the parametric Risch equation.
- `reduce.rs`: the integration algorithm and its obstructions.
- `read.rs`, `write.rs`: expressions to towers and back.

Limits that end in no claim: 8 generators, a squarefree denominator above degree
24 in one generator, multiples of an angle above 64, and resonances above 128.
The independence test doesn't look at residues, so a rate with simple poles only,
as in `exp(arctan(x))` or `sin(log(x))`, is never admitted.
An integral that no method solves now costs one more attempt; that cost is not
measured.

### One equation

Everything rests on one function. Given `f` and `g₁, …, gₘ` in a tower of
height `n`, it returns a ℚ-basis of all `(y, c₁, …, cₘ)`, with `y` in the
tower and `cⱼ ∈ ℚ`, such that

`Dy + f y = c₁ g₁ + … + cₘ gₘ`.

Limited integration is the case `f = 0`. "Is `f` a logarithmic derivative?" is
the case `m = 0`. The Risch equation is the case `m = 1`.

1. Write `y = q/d`. At a normal prime a pole of `y` is a pole of some `gⱼ`, or
   `f` has a simple pole there with residue a positive integer, which is
   then the order. At the special prime, and for the degree, cancellation
   needs a logarithmic derivative, treated below.
2. Clear denominators: `A Dq + B q = Σ cⱼ Gⱼ` with polynomials and `deg q ≤ N`.
3. Keep a ℚ-basis of partial solutions, each with its residual. For a primitive
   or exponential `t`, go down from `t^N`. If `deg B > deg A`, each coefficient
   follows by division. Otherwise it solves the same problem one level down,
   and its complete solution space replaces the basis. Nothing is guessed,
   and a homogeneous solution is one more basis element.
4. For a tangent `t`, go up in powers of `p = t² + 1`. Since `D(pᵏ) = 2kηt pᵏ`,
   the coefficient `b t + a` of `pᵏ` solves an equation over `K[t]/(p)`, which is
   `K(ⅈ)`. This is the coupled system, as a single equation.
5. A residual that remains is a linear condition on the basis.

Over `K(ⅈ)` a tangent below is no longer a separate case: with
`τ = (t − ⅈ)/(t + ⅈ)`, `Dτ = 2ⅈη τ`, so `τ` is an exponential. This
substitution is rational and is undone exactly, and real input gets a real
answer.

### Bounds by places

At the cancellation points we need the integer `m` with `α + m η = −Dz/z`. A
logarithmic derivative `Dz/z` satisfies, in any such tower:

- it has no multiple normal pole, so its Hermite part is 0;
- it is bounded at `t = ∞` of a primitive or exponential, and at the pole `t = 0`
  of an exponential;
- its value at `t = ∞` is a logarithmic derivative below, plus an integer
  multiple of `η` if `t` is an exponential;
- over the constants it is 0.

These are linear conditions on `m` over ℚ, and necessary ones, so a bound from
them is never too small. The same conditions are the independence test: a
new exponential rate (or `2ⅈ` times a tangent's) which no combination of the
earlier ones satisfies is transcendental and adds no constant. A primitive
is admitted if its derivative is not a derivative in the field so far.

### What a negative answer means

"Not elementary" is stated only after the tower was admitted, and only when a
complete solution space is empty or a residue is not constant. A cutoff, a
dependent generator, or an unread part gives no claim. The constants are
ℚ. An equation with coefficients over ℚ that has a solution over a larger constant
field has one over ℚ, by averaging over conjugates.

### Answers along the reals

An answer in `tan(x/2)` has a pole at odd multiples of `π`, even where the
integrand is regular. So each element is written in `sin x` and `cos x`, by dividing
numerator and denominator by the same power of `1 + t²`. Each logarithm gets the
power of `1 + t²` that makes its argument a function of `sin x` and `cos x`, and the
remaining multiple of `log(1 + cos x)` is 0 where the integrand is regular. An
arctangent of such an argument could jump, so that answer is refused for real
`x`. A claim of non-elementarity isn't affected.

Along the reals a logarithm is written `log(|s|)` only if every generator is known to be
real. `log(x)` is not for negative `x`, and then the answer keeps `log(s)`.

Every answer must pass the independent derivative check before it is used.

## Algebraic generators

Out of scope here. They would need:

- an integral basis of `K(t)[y]/(F)` and Hermite reduction with respect to it
  (lazy reduction is enough at first);
- residues at the places over each pole, including branch places, and the test
  that a divisor is torsion, by reduction modulo two good primes. That test is
  what decides the logarithmic part on a curve of positive genus;
- the parametric Risch equation over an algebraic extension of a tower, where the
  coefficients of `y` in the basis form a linear differential system;
- Risch's structure theorem with algebraic generators, which decides whether a
  root of a tower element is already in the tower.

Genus 0 is different: a rational chart returns it to the transcendental case.

## Open choices

1. **Order in `auto`.** The general algorithm runs last in `auto`, after Rubi and
   the changes of coordinates, so no present answer changes. In `risch` it runs
   after the existing tower. Running it before Rubi would give a decision sooner,
   but different forms.
2. **Texts of new obstructions.** They need new sentences, in `reduce.rs`. The
   existing sentences are unchanged.
3. **More negative claims.** `exp(sin(x))` now gets an attempt "not elementary",
   where the design page says that it receives none. The recorded
   `not_elementary` certificate is unchanged and doesn't cover it.
4. **One algorithm or two.** Once measured, the general algorithm could replace
   the special cases in `nested/`. Until then both stay.
5. **Parameters.** They fit as constants of the base field, but then every inverted
   polynomial in them is a condition that must become a case. Should those
   cases go through the present `cases::split`?
6. **Hyperbolic functions** are read as `exp(u)`, and answers stay in `exp(u)`.
   Writing them back as `sinh` and `cosh` would match the input.
