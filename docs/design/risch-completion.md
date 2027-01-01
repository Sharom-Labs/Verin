# Completing the Risch algorithm for transcendental functions

**Proposed.** The code described under [What is written](#what-is-written) has
not been compiled or run yet. The integrals on this page were worked out by
hand, and those with functions that are not elementary were differentiated
numerically outside Verin. The existing algorithm is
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
| Parametric logarithmic derivative | exact rates and shifted ones, as separate cases | towers with a tangent | `logextint` | `exp(x) tan(x)` needs `1 + 2ⅈn ≠ −Dz/z` over `ℚ(ⅈ)(x)`; `exp(arctan x)` needs the residues `∓ⅈ/2` of `1/(1+x²)` | written: necessary and sufficient conditions, place by place |
| Structure theorem | exponentials and logarithms, in several partial normal forms | tangents, arctangents | linear relations over ℚ; the source notes that it "may miss some relations" without Schanuel's conjecture, and stops on a "Hidden constant" | `exp(x) tan(x)`, not elementary, needs `x` and `ⅈx` independent | written for admission; rewriting of dependent generators stays partial |
| What a refusal says | an exact obstruction, or nothing | | an unevaluated integral in both cases, so a user can't tell a proof from a limit | `∫ exp(sin x)` is not elementary | written |
| Parameters in the constants | single affine or monomial modes, with case splits | any other tower over `ℚ(a, …)` | treated as transcendental constants, without conditions | `∫ x exp(a x)/(1 + a x)²` = `exp(a x)/(a²(1 + a x))` if `a ≠ 0`, `x²/2` if `a = 0` | written for symbols; see [Letters](#letters) |
| Functions beyond the elementary ones | none in the tower; Rubi's rules for some | all else | `li`, `Ei`, `erf`, `dilog`, partly by pattern | `∫ exp(x²)(1 + 1/x)` = `√π erfi(x)/2 + Ei(x²)/2` | written; see [Other functions](#other-functions) |
| Algebraic constants | one certified constant in one exponential | towers over `ℚ(√2)`, `ℚ(π)` | expressions as constants | `∫ x tan(√2 x)²` | **open** |
| Algebraic generators | pullbacks only | the rest | Trager's algorithm for a pure algebraic function; mixed towers partly ("unimplemented" errors) | `∫ exp(x)/√(1 + exp x + x)` | designed, [not written](#mixed-towers) |

## What is written

`crates/integration/src/risch/general/` is a second, uniform algorithm. It runs
only where the existing one gives no answer.

- `scalars.rs`: what the algorithms need of a coefficient field, for `K` and for
  `K(ⅈ)`, and the change of coordinates between them.
- `linear.rs`: linear relations over ℚ and over ℚ(letters), and integer roots of
  residue polynomials.
- `letters.rs`: letters as constants, and where a proof with letters holds.
- `tower.rs`: generators of three kinds, the derivation, and the canonical
  representation.
- `logarithmic.rs`: which combinations are logarithmic derivatives. This is
  also the independence test.
- `bounds.rs`: poles and degrees of a solution.
- `equation.rs`: all solutions of the parametric Risch equation.
- `reduce.rs`: the integration algorithm and its obstructions.
- `functions/`: integrals that are not elementary.
- `certificate.rs`: answers and logarithmic derivatives multiplied out.
- `read.rs`, `shapes.rs`, `write.rs`: expressions to towers and back.

Limits that end in no claim: 8 generators, a squarefree denominator above degree
24 in one generator, multiples of an angle above 64, resonances above 128, and 4
letters. Where a denominator above degree 24 occurs in a rate, its residues are left
out of the independence test, which then only admits less.
An integral that no method solves now costs one more attempt; that cost is not
measured.

### One equation

Everything rests on one function. Given `f` and `g₁, …, gₘ` in a tower of
height `n`, it returns a basis, over the constants `C = ℚ` or `ℚ(letters)`, of all
`(y, c₁, …, cₘ)`, with `y` in the tower and `cⱼ ∈ C`, such that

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

### Bounds

Each bound follows from orders at one place. The cases are those of Bronstein,
sections 6.1 (normal poles), 6.2 (special poles), and 6.3 (degrees); `v` is the order
of `y` at the place, negative for a pole.

| Place | If nothing cancels | What a cancellation needs |
|---|---|---|
| a normal prime `p` | a pole of `y` of order `m` gives one of order at least `m + 1` in some `gⱼ` | `f` has a simple pole at `p` with residue `m`, a positive integer |
| `t = 0`, `t` an exponential, `f` regular there | `gⱼ` has a pole of the same order | `f(0) − mη = −Dz/z` |
| `t² + 1 = 0`, `t` a tangent, `f` regular there | the same | `f(ⅈ) − 2mⅈη = −Dz/z` over `K(ⅈ)` |
| `t = ∞`, `t` a primitive, `deg f ≤ 0` | `deg y ≤ max deg gⱼ` | `f(∞) = −Dw/w`, and then `deg y ≤ max deg gⱼ + 1`, or `f₁ + N Dt` is a derivative, `f₁` the coefficient of `1/t` |
| `t = ∞`, `t` an exponential, `deg f ≤ 0` | the same | `f(∞) + Nη = −Dz/z` |
| `t = ∞`, `t` a tangent, `deg f ≤ 1` | `deg y ≤ max deg gⱼ − 1` | the coefficient of `t` in `f` is `−Nη` |

If `f` has a larger pole than the table allows, its leading term decides alone.

These cancellations are easy to miss when the exponent holds a logarithm of the field below.
For `exp((log(x)² + 1)/log(x))` and `t = log(x)`, `f = 1/x − 1/(x t²)`, so `f(∞) = 1/x =
−D(1/x)/(1/x)`, and `log(x)/x` solves an equation whose right side `(1 − 1/t)/x²` has degree
0. The older solver in `nested.rs` left out this case over `ℚ(x)` and called the
integral not elementary; it is repaired, and the solver here is tested with the same inputs.
With an exponential `t = exp(x)`, `f(∞) = 1/x − 1` cancels at degree 1 in the same way.

### Logarithmic derivatives

At the cancellation points we need the integers `m` with `α + mη = −Dz/z`. The book's
procedure for this, the parametric logarithmic derivative problem (section 7.3), is
a heuristic that compares coefficients. Residues decide it. `v` in `K(t)` is a
rational multiple of a logarithmic derivative exactly if, for `t` a primitive or an
exponential,

- its Hermite part is 0;
- it has no polynomial part of positive degree and no pole at the special `t = 0`;
- its residue `v p/Dp` at each irreducible `p` is a rational number `e`;
- what remains after `Σ e Dp/p`, an element of `K`, is of the same kind in `K`, plus
  a rational multiple of `η` if `t` is an exponential; over the constants it is 0.

One direction: `Dz/z` has the order of `z` as its residue. The other: with these
residues, `v − Σ e Dp/p` has no normal pole left. All of this is linear over ℚ in `v`
and the unknown numbers `e`, so one elimination answers it for any combination of
several elements. The irreducible factors come from factoring over ℤ, and over
`K(ⅈ)` from the norm (Trager 1976). The answer names `z`, and the identity is
multiplied out before it is used.

The same conditions are the independence test (Bronstein, Theorems 5.1.1 and
5.1.2): a new exponential is transcendental and adds no constant exactly if its rate
is no rational multiple of a logarithmic derivative; for a tangent, `2ⅈ` times its
rate over `K(ⅈ)`. So `exp(arctan(x))` and `sin(log(x))` are admitted, while
`exp(log(x)/2)` is not. A primitive is admitted exactly if its derivative is not a
derivative in the field so far.

### What a negative answer means

"Not elementary" is stated only after the tower was admitted, and only when a
complete solution space is empty or a residue is not constant. A cutoff, a
dependent generator, or an unread part gives no claim. The constants are
`C`. An equation with coefficients over `C` that has a solution over a larger constant
field has one over `C`, by comparing coefficients in a basis of the larger field.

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

### Letters

A symbol free of the variable is a letter: a constant that is algebraically
independent over ℚ. Letters are further variables of the same field with derivative
0. Two things change. Solution spaces are spaces over `ℚ(letters)`, found by an
elimination whose pivots are elements of that field. Logarithmic derivatives stay a
question over ℚ: `exp(a x)` and `exp(x)` are independent for a letter `a`.

What an answer says about numbers in place of the letters depends on the answer.

**An antiderivative** is an identity of rational functions in the letters, the
variable, and the generators. It survives every value at which no denominator becomes
the zero polynomial. The arguments of `Ei`, `Ci`, and logarithms, and the discriminant of a
pair of residues, must not vanish either: `Ei(a x)` is no answer for `exp(a x)/x` at `a = 0`.
Where generators become dependent the identity still holds, but a polynomial in them can
vanish, as `exp(a x) − 1` does at `a = 0`. If an answer has such a denominator and the
integrand has not, there is no answer. All other denominators are conditions. In `integrate` each becomes a case: where it vanishes,
the integrand is integrated again. A denominator whose coefficients have only common
zeros of higher codimension, as `a x + b`, is no condition if it is one of the
integrand; otherwise one of its coefficients is taken, which gives one case more than
needed and nothing false.

**A proof that there is none** is a computation. At a value where every step has the
same outcome it is a proof too. Three kinds of steps depend on the value, and all of them
are kept:

1. an element was used as not zero: an inverted element, a leading coefficient that
   fixed a degree, or a derivative that showed a residue to vary. The exceptions are the
   common zeros of its coefficients, a proper algebraic set;
2. a polynomial had no further integer root, or a denominator no further factor;
3. a list of elements had no further rational relation.

The last two have infinitely many exceptions in general, and must: `xᵃ eˣ`, read as
`exp(x + a log x)`, has an elementary integral exactly for `a = 0, 1, 2, …`. They can't be
listed, so they are named, and each given value can be decided by integrating
there. The list of the first kind is complete but can contain values at which
the result holds as well, since it follows one computation. Nothing is claimed there.

### Other functions

Where a level of the tower has no elementary integral, terms with other functions are
searched whose derivatives, taken away, leave an elementary rest. Then that level is
integrated again. The elementary algorithm is used unchanged.

| Level | Term | Candidates | Decided by |
|---|---|---|---|
| `t = exp(u)`, power `tʲ`, `w = j u` | `Ei(w − τ)` | `τ` is the value of `w` at a pole of the coefficient, or 0, or `w(∞)` | the parametric equation with the right sides `a`, `Dw/(w − τ)`, `Dv` |
| the same | `erf(s v)`, `erfi(s v)` | `w − τ = r v²`, `τ` a value of `w` at a zero of `Dw` | the same equation |
| `t = exp(u)`, pole at `t = β` | `Σ ± ρₖ Liₖ(t/β)` | the coefficient over `ηβ` is `ρ₁`, and `Dρₖ = η ρₖ₊₁` ends at 0 | repeated derivatives |
| `t = log(u)`, pole at `t = β` | `Ei(r(t − β))` | the coefficient over `Dt` is a Laurent polynomial in `u` | growth in one generator, one power at a time |
| `t = log(u)`, `t/(x − b)` over ℚ(letters)(x) | `Li₂((x − b)/(a − b))` | `u` splits into linear factors `x − a` | always an answer |
| `t = tan(v)`, pole of order `r` at `t² + 1`, `w = 2 r v` | `Ci`, `Si` of `w − τ`; Fresnel integrals | as for an exponential | the coupled system, with a cosine and a sine for each candidate |

If `τ` is not rational, the sums `Σ τᵏ Dw/(w − τ)` over its conjugates are used as right
sides, so the decision is still made over ℚ. Two real conjugates are written with a square
root. For complex ones, or more than two, the integral stays as it is, and the stronger
claim below is not made. Error functions are only tried for rational `τ`. Two conjugate `τ` can
both give squares, as in `∫ exp(−x² − 2/x²)` with `τ = ±2√2`; such a pair is recognized, and the
stronger claim is not made there either.

Examples, checked numerically:

- `∫ exp(x)/((x+1)(x−3)²)` = `exp(x)·(−1/(4(x−3)))` + `exp(−1) Ei(x+1)/16 + 3 exp(3) Ei(x−3)/16`
- `∫ x²/(log(x)+1)` = `exp(−3) Ei(3 log(x) + 3)`
- `∫ x² exp(x)/(exp(x)+1)` = `x² log(1+eˣ) + 2x Li₂(−eˣ) − 2 Li₃(−eˣ)`
- `∫ cos(x² + x)` by Fresnel integrals of `(2x+1)/√(2π)`

**What is claimed.** That an integral has no expression with elementary functions,
error functions, and exponential or logarithmic integrals is stated only over `ℚ(x)` with one
generator `exp(u)` or `log(u)`, without letters, and for the logarithm with `u` no constant
times a proper power. The proof rests on the theorem of Singer, Saunders, and
Caviness (1985); it is written out at `is_decided_class` in `functions/mod.rs`. So
`exp(x³)` and `1/((1+x) log x)` have no such integral. Cherry's algorithms (1985, 1986) decide larger
towers and are the next step: with several generators `w − τ` can be a square, or a
logarithm a combination, only after the constants of the upper generators are chosen.

Nothing negative is claimed for polylogarithms, and nothing for sine, cosine, and Fresnel
integrals. Baddoura (2006) proves that an integral with dilogarithms is, up to
elementary terms, a sum of `c D(φ)` for the Bloch–Wigner–Spence function `D`, with `φ`
in the field. A complete search must find these `φ` from the identities of `D`; the
search here only uses poles.

Error functions appear with `√(−r)`. With letters in `r`, the formula holds for either
sign because `erf` is odd, under the condition `r ≠ 0`. Fresnel integrals need the sign, so `r`
must be a number there.

The logarithms next to a dilogarithm are principal logarithms, not `log|·|`, because the
derivative of `Li₂(w)` on `w > 1` has the principal `log(1 − w)`. Such an answer can be
complex on a part of the real line.

### Certificates

| Claim | Certificate | Checked by |
|---|---|---|
| an antiderivative | its parts as elements of the tower, residue polynomials, and terms | `certificate.rs`: derivation, field arithmetic, a trace |
| a term with another function | its argument, its monomial `z`, and its constants | `checked_derivative`: `Dz = z Dw`, constants constant, weights in a chain |
| `v` is a logarithmic derivative | `z` as a product of powers | multiplied out |
| no elementary integral | the sentence of the obstruction, and the exceptions for letters | nothing yet |

`integrate` also applies its own derivative check to each expression. That covers
what the tower can't see: constant factors such as `exp(−τ)`, and the reading and
writing of functions. In Lean a positive answer needs the derivatives of the functions
(`Real.hasDerivAt_exp`, `Real.hasDerivAt_log`, `Real.hasDerivAt_arctan`,
`Real.hasDerivAt_tan`), the rules of `HasDerivAt`, then `field_simp` and `ring`. For
`Ei`, `erf`, and `Li₂` the definitions as integrals give the derivative by the
fundamental theorem of calculus (`intervalIntegral.integral_hasDerivAt_right`). A
negative answer needs Liouville's theorem, which Mathlib has for
fields with algebraic steps (`IsLiouville`), and the degree arguments above, which it
has not.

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

## Mixed towers

Towers with both transcendental and algebraic generators: Bronstein, *Integration of
elementary functions*, J. Symbolic Comput. 9 (1990), after Trager (1984). Designed here,
not written. The [algebraic functions](algebraic-integration.md) of a separate proposal supply
the curve; this page's tower supplies the derivation. Neither depends on the other, and
only these operations cross the line.

### What a level needs from the field below

A level `K(t)` asks its coefficient field `K` for four things, and never looks
inside:

```rust
trait CoefficientField {
    type Element;
    fn derive(&self, a: &Self::Element) -> Outcome<Self::Element>;
    /// A basis over the constants of (y, c) with Dy + f y = Σ cⱼ gⱼ.
    fn solutions(&self, f: &Self::Element, rights: &[Self::Element])
        -> Outcome<Vec<Solution<Self::Element>>>;
    /// The rational combinations that are logarithmic derivatives of
    /// radicals, each with its argument.
    fn logarithmic_derivatives(&self, values: Vec<Self::Element>)
        -> Outcome<Vec<LogarithmicDerivative<Self::Element>>>;
    fn integrate(&self, f: &Self::Element) -> Outcome<Answer>;
}
```

In the code these are `Tower::derive`, `solutions`, `logarithmic_derivatives`, and
`level`, with the height as the argument that selects the field. The recursion of the
first three ends at height 0, the constants. To join an algebraic field `E`, it ends at
`E` instead: `constant_solutions` and the last row of `logarithmic_derivatives`
are the two places that change.

### An algebraic field below a transcendental generator

`E = ℚ(x)[y]/(F)`, as in `∫ exp(√x)` or `∫ log(x + √(x²+1))`. `E` must supply the trait.

- **`solutions`.** Let `P` be a place of `E`, `e` its index over `x`. Outside the poles
  of `f` and `gⱼ` and the ramified places, `y` is regular. At a place the bound is that
  of the table above with `p` replaced by a local parameter: the order of `y` is that of a
  `gⱼ`, raised by what differentiation or `f` adds, or `f dx` has a simple pole with an integer
  residue there, which is then minus the order. The places over `x = ∞` are
  treated alike. So `y` lies in a Riemann–Roch space `L(A)` with an explicit divisor `A`, and
  `riemann_roch.rs` gives a basis `y₁, …, yₙ` of it over ℚ. Then
  `Σ aᵢ (Dyᵢ + f yᵢ) = Σ cⱼ gⱼ` is linear algebra over ℚ. This is complete.
- **`logarithmic_derivatives`.** `f dx` must have simple poles only, and rational residues;
  after multiplying by their denominator, its residue divisor must be torsion, of
  order `n` say, with function `u`; and `n f dx = du/u` must hold exactly, not only up to
  a differential of the first kind. For several elements, the residue condition
  is linear over ℚ; the torsion condition is not one elimination. The rational
  combinations with a torsion divisor form a subspace, and finding it needs relations between
  several classes in the Jacobian. Reduction modulo good primes bounds them from above.
  For one element, the existing torsion test decides.
- **`integrate`** is the algebraic integrator as it is.

An obstruction to a claim: if torsion is undecided, so is the admission of the
generator, and no negative claim follows.

### An algebraic generator on top

`E = K(t)[y]/(F)`, as in `∫ (1 + exp x)/√(1 + x + exp x)` = `2√(1 + x + exp x)`.

1. **Derivation.** `Dy = −F^D(y)/F_y(y)`, with `F^D` the derivative of the
   coefficients. `Tower::derive_polynomial` implements the `Derivation` trait of the
   algebraic side. Its `FunctionField` takes `K` as the field of coefficients; that
   `K` is not constant under `D` matters only from step 4 on.
2. **Integral basis** over `K[t]`, unchanged. At a place of index `e` over a normal prime
   `p`, a local parameter `π` has `Dπ` of order `1 − e`, as for `d/dx`. Over a special prime
   `Dπ/π` is regular, so the denominator of the basis' derivatives has only normal
   factors. This is what `BasisDerivatives` asks for.
3. **Hermite reduction** with `hermite::reduce`, after the special primes are separated by
   `parts`. What is left has simple normal poles.
4. **Residues** at places over a normal `p` are values of `f · p/Dp`, times the index.
   The algebraic side divides by the formal derivative of the support; it must divide by
   `D` of it. A residue that is not constant proves that the integral is not
   elementary. This is the criterion of the tower, place by place.
5. **Logarithms.** For a ℚ-basis of the residues, the divisors must be torsion on a curve
   over `K`. Put values for `x` and the generators and reduce modulo a prime, such that the
   curve stays smooth: the torsion prime to the characteristic maps injectively. So the test by
   two primes of good reduction applies, with reduction from `K` in place of ℚ.
6. **What remains** has poles only at infinity and over special primes. Its integral is
   sought as `Σ yᵢ bᵢ` in the basis. Comparing powers of `t`, or of the special
   prime, gives for the coefficients a *system*
   `DY + M Y = G` over `K`, no longer one equation: the basis elements mix. For a square
   root, `M` is diagonal and the system is a list of parametric equations, which
   `solutions` decides. In general the system must be solved in `K`: over `ℚ(x)` by
   Barkatou's algorithm for rational solutions of systems (J. Symbolic Comput. 28
   (1999)), over higher fields by Singer's reduction (J. Symbolic Comput. 11 (1991)).

Order of work: first square roots and other simple radicals on top of a tower, where `M` is
diagonal and steps 1 to 4 and 6 are complete, with step 5 by the existing torsion test; then an
algebraic field below, which needs only the Riemann–Roch space; then general `M`. Before all
that, a generator `yⁿ = g` must be shown to have degree `n` over the field: `g` is no
`d`-th power there for a prime `d` dividing `n`, and not `−4` times a fourth power if 4
divides `n` (Lang, *Algebra*, VI, 9.1), which factoring over ℤ decides.

What both sides should share later: the trait for a field with exact zero tests, the
dense polynomials over it, and the record of polynomials in letters that must not
vanish. Each side has its own copy of them now.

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
5. **Other functions in `risch`.** `method="risch"` decides elementary integrals, so an
   integral with `Ei` is not its answer: the integral stays, with the reason. `auto`
   gives the other functions, after Rubi. Recommendation: keep this. An own argument for the
   allowed functions would be a new public name, to be decided by the owner.
6. **Hyperbolic functions** are read as `exp(u)`, and answers stay in `exp(u)`.
   Writing them back as `sinh` and `cosh` would match the input.
7. **Exceptions of a proof with letters.** They are in the sentence of the attempt now, and as data
   only in the answer of `integrate_over_tower` in Rust.
   Recommendation: a field of its own in the Python record, as in this proposed example.

   ```python
   >>> integrate(exp(a*x**3), x).incomplete_parts[0].attempts[0].exceptions   # proposed
   [a == 0]
   ```
8. **Order of the cases.** A condition on a letter is a case of a `Piecewise`, as for rational
   functions. At most three levels of cases are opened; beyond that the condition stays as a
   guard with the integral itself as the other branch.

## Limits

- Constants other than numbers and symbols, such as `π`, `√2`, or `exp(a)`, are not read. A
  single transcendental number could be a letter, but independence of two is unknown, and an
  algebraic one needs factoring over its field.
- A dependent generator ends the attempt, though its logarithmic derivative names the
  product `z` with `exp(u)ᴺ = c z`. To use it, the constant `c` must be known exactly.
- More than two conjugate constants in `Ei`, or complex ones, are found but not written. A sum
  over the roots of a polynomial would write them.
- Integrals with `Ei` and `erf` over more than one generator are found if the constants come from
  poles in one generator at a time; a failure there proves nothing.
- The comparison of an answer's derivative with the integrand costs about as much as the
  integration. It has not been measured.

## References

- J. Baddoura, *Integration in finite terms with elementary functions and dilogarithms*, J. Symbolic
  Comput. 41 (2006).
- M. Bronstein, *Integration of elementary functions*, J. Symbolic Comput. 9 (1990);
  *Symbolic Integration I*, 2nd ed., Springer 2005.
- G. W. Cherry, *Integration in finite terms with special functions: the error function*,
  J. Symbolic Comput. 1 (1985); *…: the logarithmic integral*, SIAM J. Comput. 15 (1986).
- M. Rosenlicht, *On Liouville's theory of elementary functions*, Pacific J. Math. 65 (1976).
- M. F. Singer, B. D. Saunders, and B. F. Caviness, *An extension of Liouville's theorem on
  integration in finite terms*, SIAM J. Comput. 14 (1985).
- B. M. Trager, *Algebraic factoring and rational function integration*, SYMSAC 1976;
  *Integration of algebraic functions*, thesis, MIT 1984.
