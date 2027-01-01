# Recurrences, sums in difference fields, and infinite sums and products

**State.** The crate `verin-summation` has the algorithms, their checks, and
tests. It has not been compiled, and no test has run. It is not linked by
`verin`: there is no operation, no declaration, and no binding, and
[`sum`](sum.md) and [`product`](product.md) still use their own methods.
Everything below under "Proposed surface" is a proposal.

## What it answers

| Question | Module | Answer |
|---|---|---|
| `Σ aᵢ(n) y(n+i) = g(n)` with values | `recurrence::initial_values` | the sequence; or the first index whose value those before leave free; or the index where the values contradict the recurrence; or no closed form |
| polynomial, rational, and hypergeometric solutions | `recurrence::{polynomial,rational}_solutions`, `hypergeometric` | a basis, and what may be missing |
| order one with any such right side | `recurrence::first_order` | a product times a sum, always |
| `Σ_{j<n} f(j)` with nested sums, powers, and factorials | `difference_field` | a telescoper, or that there is none |
| `Σ_{n≥m} f(n)` | `infinite`, `sums` | convergence, and a value with its conditions |
| `Π R(j)`, finite or infinite | `product` | gamma functions, with the first zero and the first pole |

## Recurrences

- *Polynomial solutions* (Abramov 1989; Petkovšek 1992): a degree bound from
  the operator in powers of the difference, then linear algebra.
- *Rational solutions* (Abramov, ISSAC 1995): a universal denominator, then
  polynomial solutions.
- *Hypergeometric solutions* (Petkovšek's Hyper, J. Symbolic Computation 14,
  1992; *A = B*, chapter 8): all pairs of monic divisors of `a₀(n)` and
  `aᵣ(n-r+1)`. The scale `t` is an exact algebraic number of any degree. When
  one solution is found, the rational solutions of the twisted recurrence
  give its whole class.
- *Constant coefficients*: `nʲ tⁿ` for each root `t`, with its multiplicity.
  A term stands for all roots of an irreducible factor, so values stay in the
  field of constants, and no radicals are needed.
- *Right sides* `r(n) Π ρ`: a solution `u(n) Π ρ` with rational `u`. Resonance
  needs no special case: it is a higher degree of `u`.

**Singular indices.** Where the leading coefficient vanishes at `n`, the
recurrence does not determine `y(n+r)`. Values are computed one by one past
the last such index, and the formula starts there. So
`(n-2) y(n+1) = (n+1)(n-2) y(n)`, `y(0) = 1` has the free value `y(3)`, while
`(n-2) y(n+1) = y(n)`, `y(0) = 1` has no solution. Where the lowest
coefficient vanishes, the sequence forgets a value and can enter the span of
the solutions found, so that the fit is tried again past the last such index
before "no closed form" is said. A free value is free as far as the values
before it say; one given later can still determine it.

**When "none" is a theorem.** Hyper tries divisors over the constants. That
covers the algebraic closure only if `a₀` and `aᵣ` split into linear factors;
otherwise the answer carries `Limit::Factors`, unless the dimension is already
the order. With parameters, special values can have more solutions, or make a
full basis dependent, and the answer carries `Limit::Parameters`.

## Sums in difference fields

A tower over `K(n)` has products `p(n+1) = α(n) p(n)`, the sign `(-1)^n`, and
sums `s(n+1) = s(n) + f(n)`. (M. Karr, J. ACM 28, 1981, 305-350; C. Schneider,
J. Symbolic Computation 43, 2008, 611-644, and 72, 2016, 82-127.)

- Telescoping goes down the sums, and in each from the highest power;
  at the bottom is one recurrence of order one for each product, solved by
  rational functions.
- A product is adjoined only if it is independent of the others. The orbits
  of its factors under integer shifts, and a coprime base of the scales,
  decide that. Otherwise it is written with the others: `4ⁿ` as `(2ⁿ)²`.
- A sum is adjoined only if it does not telescope, so the constants do not
  grow. This makes "no telescoper" a theorem about the field (Karr's
  theorem), and is reported as `proved`. It is not reported as proved with
  parameters, with scales that are not rational numbers, or above a degree
  limit.
- Several summands with unknown constants are solved together, which is
  creative telescoping when they are shifts in a parameter.

"No telescoper" is about the tower: `Σ H(n)/n` has none until `Σ 1/n²` is
there. `reduce` looks for such a rational remainder.

## Infinite sums

Convergence is decided by theorems only: d'Alembert, Gauss (which contains
Raabe's test), Dirichlet for alternating terms, terms that do not tend to zero,
and comparison with `bⁿ n^A (log n)^m` for sums with harmonic numbers. With a
parameter in Gauss's exponent the answer is the exact half plane. The comparison
never shows divergence.

Values, in this order:

1. Rational summands: partial fractions at the exact roots, and polygamma
   functions (DLMF 5.7.6, 5.15.1). Poles at positive integers give rational
   numbers and zeta values; conjugate roots with an integer sum give a
   cotangent.
2. A telescoper and its limit, with the values of simpler sums.
3. Hypergeometric series, by the theorems below. The parameters are read from
   the quotient of consecutive terms, and matched exactly in every order.

| Theorem | Series | Hypotheses kept |
|---|---|---|
| exponential | `₀F₀(z)` | none |
| binomial | `₁F₀(a; z)` | `abs(z) < 1`, or `z = -1` and `Re a < 1` |
| Gauss | `₂F₁(a, b; c; 1)` | `Re(c-a-b) > 0` |
| Kummer | `₂F₁(a, b; 1+a-b; -1)` | `Re b < 1` |
| Gauss's second | `₂F₁(a, b; (a+b+1)/2; 1/2)` | |
| Bailey | `₂F₁(a, 1-a; c; 1/2)` | |
| Saalschütz | `₃F₂(-n, a, b; c, 1+a+b-c-n; 1)` | `n` a nonnegative integer, `(c)ₙ ≠ 0`, `(c-a-b)ₙ ≠ 0` |
| Dixon | `₃F₂(a, b, c; 1+a-b, 1+a-c; 1)` | `Re(1+a/2-b-c) > 0` |
| Watson | `₃F₂(a, b, c; (a+b+1)/2, 2c; 1)` | `Re(2c-a-b) > -1` |
| Whipple | `₃F₂(a, 1-a, c; e, 1+2c-e; 1)` | `Re c > 0` |
| Dougall | `₅F₄(a, 1+a/2, b, c, d; …; 1)` | `Re(1+a-b-c-d) > 0` |

From Gauss on, no lower parameter may be a nonpositive integer. A hypothesis
that fails for numbers rules the theorem out; one about symbols is returned.

## Products

`Π_{j=m}^{n-1} (j-s) = Γ(n-s)/Γ(m-s)` where `s` is no integer `≥ m`. For an
integer root `s ≥ m` the product is `(-1)^(n-m) (s-m)!/(s-n)!` up to `n = s`,
zero after a zero, and undefined after a pole. The limit follows from
`Γ(n+a)/Γ(n+b) ~ n^(a-b)`: a value, zero, infinity with its sign, or two
values in turn.

## Certificates

Each check uses only arithmetic of rational functions, not the search.

| Answer | Check | Lean |
|---|---|---|
| sequence | put into the recurrence for each group of equal products; the values up to the last singular index one by one; no later index is singular | `field_simp`, `ring`, `Finset.prod_range_succ`, `Nat.le_induction` |
| telescoper | `g(n+1) - g(n) = f(n)` expanded; no integer pole from the start on | `Finset.sum_range_sub` |
| partial fractions | added up again through the conjugates | `field_simp`, `ring` |
| finite product | factors multiplied out without a gcd | `Finset.prod_range_succ`, `Complex.Gamma_add_one` |
| hypergeometric value | the theorem's statement is built again and compared; every open hypothesis is present | the theorem itself |
| theorem in a parameter | `t'(n) - λ t(n) = R(n+1) t(n+1) - R(n) t(n)`, `R(0) = 0`, no pole of `R` at `0, 1, 2, …`, and the growth of `R(n) t(n)` (`infinite::shift_certificate`) | `Finset.sum_range_sub`, and a limit |

The last row is a Wilf-Zeilberger certificate: it shows that both sides of a
theorem satisfy the same recurrence in a parameter. It is no whole proof: that
the boundary term and the limit in the parameter are right remains. "None" and
"divergent" have no certificate beyond the cited theorem.

## Shared algebra

`field`, `polynomial`, and `linear_algebra` are copies of the modules in
`verin-differential-equations`, with one more method,
`ConstantField::is_generic`. Recommendation: move them into one internal crate
under both as soon as both are on the same branch.

## Proposed surface

Not built, names open:

```python
n, k = Integers.symbols("n, k")
y = Function("y")

fibonacci = solve_recurrence(y(n + 2) == y(n + 1) + y(n), y(n), values={y(0): 0, y(1): 1})
solve_recurrence(y(n + 1) == (n + 1) * y(n), y(n), values={y(0): 1})  # n!

sum(1 / (n**2 + 1), n, (0, oo))      # 1/2 + pi*coth(pi)/2
sum(k * factorial(k), k, (0, n - 1))  # n! - 1
```

A free value would be a solution with a constant, and contradicting values an
empty solution set.

## Open choices

1. A new `solve_recurrence`, or `solve` with an unknown sequence?
   *Recommended*: a separate operation, as for differential equations.
2. Is "no telescoper" shown to users? *Recommended*: as evidence on the sum
   that stays unevaluated, naming the tower it is about.
3. Order of methods in `sum`: *recommended* is this crate after the present
   exact folds, which are cheaper.
4. `H(n)` as a function of its own, or as `sum(1/k, k, (1, n))`?
   *Recommended*: a function, since polygamma needs a shift by one.

## Limits

- Van Hoeij's improvement of Hyper is not there; with many factors the search
  stops with `Limit::Candidates`. Order at most 32, degree at most 300.
- Pivots that depend on parameters become conditions `≠ 0`, and some may not be
  needed. No case split is made for them.
- Hypotheses of the theorems are not the weakest ones for series that end, or
  for a symbolic argument on the unit circle.
- The value of a theorem can have a gamma function in a denominator at a pole
  for special parameters, as Gauss's has for `c - a = 0`. The sum is zero
  there, and the written value is not defined. *Recommended*: a reciprocal
  gamma function, which is entire.
- A nested sum that starts before the outer one is read only with a rational
  body, and not at all where its body contains the outer index.
- Divergence of sums with nested sums is not decided.
- `(a n + b)!` needs a small integer `a`, and a rational first value. Binomials
  with a symbolic upper index are not read from expressions.
- Products under a sum sign, sums with two indices, and Karr's full class with
  products over sums are not read.
- Closure properties of P-recursive sequences are not part of this.
