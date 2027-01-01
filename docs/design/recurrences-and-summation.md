# Recurrences, sums in difference fields, and infinite sums and products

**State.** The crate `verin-summation` has the algorithms, their checks, and
tests, which compare the answers with plain sums of the terms. It is internal
and not linked by `verin`: there is no operation, no declaration, and no binding, and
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
| `t(k) Σ cⱼ gⱼ(qᵏ) = ΔG`, and sums with `qⁿ` | `q_series` | a q-telescoper, or a recurrence in `n` |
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
covers the algebraic closure only if `a₀` and `aᵣ` split into linear factors.
Where they do not, or where there are too many divisors, the search goes by
local types (M. van Hoeij, J. Pure Appl. Algebra 139, 1999, 109-131;
`recurrence::{local_types, complete}`):

- At each class `α + ℤ` of singularities, the exponent of a solution lies
  between two bounds. They come from the valuations of the values at
  `α + ε + n` carried across the class, for every set of first values.
- At infinity, the leading coefficients give the scale, the power of `n!`, and
  the power of `n`. These must fit the exponents of the classes, which leaves
  few choices. For each, one recurrence gives all rational factors.
- Where a factor does not split and its bounds differ, its roots may have
  different exponents. The search is made again over the field with one root,
  if that splits all such factors. So
  `y(n+2) - (2n+1) y(n+1) + (n²+1) y(n) = 0` has the solutions `Γ(n-i)` and
  `Γ(n+i)`, returned as `wider`.
- `Limit::Factors` stays where one root does not split them all.

With parameters, special values can have more solutions, or make a full basis
dependent, and the answer carries `Limit::Parameters`.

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
  grow. Then "no telescoper" is a statement about the whole field (Karr's
  theorem), and is reported as `exhaustive`. It is not reported as exhaustive
  with parameters, with scales that are not rational numbers, above a degree
  limit, or where the work is used up. Nothing here is checked by Lean.
- Several summands with unknown constants are solved together, which is
  creative telescoping when they are shifts in a parameter.

"No telescoper" is about the tower: `Σ H(n)/n` has none until `Σ 1/n²` is
there. `reduce` looks for such a rational remainder: `H(n)/n` is the difference
of `H²/2` plus `1/(2n²)`, up to shifts.

## Infinite sums

Convergence is decided by theorems only: d'Alembert, Gauss (which contains
Raabe's test), Dirichlet for alternating terms, terms that do not tend to zero,
and comparison with `bⁿ n^A (log n)^m` for sums with harmonic numbers. With a
parameter in Gauss's exponent the answer is the exact half plane.

A comparison from above shows no divergence. For that, `infinite::leading_term`
finds the exact leading term `c n^A (log n)^m` of a nested sum by the theorem of
Stolz and Cesàro, and compares with `Σ n^A (log n)^m`. So `Σ H(n)/n` diverges,
and `Σ (-1)ⁿ H(n)/n` converges by Dedekind's test. Where leading terms cancel,
or a constant of an inner sum matters, the answer is "undecided".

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

The binomial series also has its value on the circle `abs(z) = 1`, `z ≠ 1`, for
`Re a < 1`. From Gauss on, no lower parameter may be a nonpositive integer. A hypothesis
that fails for numbers rules the theorem out; one about symbols is returned.

## For which parameters

An answer carries the conditions under which its own terms are defined
(`validity`), and not every pivot of the search. For a fixed `n`, a finite sum
and its formula are rational in the parameters, so they agree wherever both are
defined. A factor that the terms divide by stays a condition where it cancels:
`(a² - 1)/(a - 1)` is no term for `a = 1`. Fractions are written without divisions by parameters that they do not
need: `1/(a n + b)` and not `(1/a)/(n + b/a)`, so that `a = 0` is no exception.

- `Σ aʲ = (aⁿ - 1)/(a - 1)` needs `a ≠ 1` only, and not `a ≠ 0`.
- `Σ 1/((j+a)(j+a+1))` needs that `n + a` has no root from the start on. The
  second factor follows by a shift, and `a + 1 ≠ 0` by putting in an index.
- For a limit, the coefficients of the highest powers must stay finite, too.

A condition is dropped as implied only if it is found at one of the first eight
indices, so a superfluous one can remain. None is left out knowingly.

## Terms in `qᵏ`

`q_series` works with `x = qᵏ`, where `q` is an indeterminate (T. H.
Koornwinder, J. Comput. Appl. Math. 48, 1993; P. Paule, A. Riese, Fields Inst.
Commun. 14, 1997). The solution is a polynomial in `x` and `1/x`, with bounds
from the outer coefficients.

- q-Gosper: `Σ qᵏ (a; q)ₖ` has the telescoper `-(a; q)ₖ/a`. `Σ 1/(1 - qᵏ)` has
  none, which is a theorem for `q` an indeterminate; at a root of unity it need
  not hold.
- q-Zeilberger: `[n, k] q^(k(k-1)/2) (-z)ᵏ` gives
  `S(n+1) = (1 - z qⁿ) S(n)`, the q-binomial theorem. What is returned is a
  recurrence for the summand. The boundary terms `G(n, high) - G(n, low)` are
  left to the caller: where the summand is zero, the certificate can have a
  pole, and `G` is not zero. Here the range has to reach to `k = n + 1`.
  Without a recurrence, the answer says whether there is none up to the order,
  or whether a limit stopped the search.
- There is no reading of q-terms from expressions, no infinite q-product, and no
  table of q-theorems.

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
theorem satisfy the same recurrence in a parameter. `infinite::value_chain` adds
what is missing for the value: the boundary term tends to zero, the series in
the limit of the parameter is found by dominated convergence (Tannery's
theorem), and the value has the same limit, by Stirling's formula.

| Theorem | Chain |
|---|---|
| Gauss, Kummer, Bailey | whole |
| Whipple | from Bailey |
| Dixon | from Kummer |
| Watson | from Gauss's second, which is *not* derived here |
| Gauss's second, Dougall, Saalschütz | cited only |

These are certificates that this crate checks, and no Lean proofs. The chain
holds first where its own conditions hold; the rest of the stated
region follows by analytic continuation. For Lean, `tendsto_tsum_of_dominated_convergence`
is the limit, and a limit of quotients of gamma functions is needed.
"None" and "divergent" have no certificate beyond the cited theorem.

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
5. A reciprocal gamma function `1/Γ(z)`, entire, with the value 0 at
   `0, -1, -2, …`? Today the values of theorems are written with
   `gamma_function(z)^(-1)`, which is not defined there. Gauss's theorem for
   `c = a` gives the sum 0 and a formula without a value. For now the
   condition is stated, which is the second choice. The choices:
   - *A function of its own (recommended).* One formula then holds wherever the
     hypotheses of the theorem do. It needs a name, zeros, derivative,
     recurrence, enclosures, and printing, and rules to and from
     `gamma_function` with the condition that `z` is no pole. Results with
     symbolic parameters change their form.
   - *A condition.* The answer excludes the poles of the denominator. Nothing
     new is needed, but true cases are lost, and the condition is not the
     weakest one.
   - *Cases.* The value is 0 at the poles and the quotient elsewhere. It is
     exact with the functions there are, but long with several denominators.

## Limits

- The search by local types stops with `Limit::Window` for singularities too far
  apart, and with `Limit::Candidates` for too many choices. Order at most 32,
  degree at most 300.
- The work of each problem is counted, before each product and common divisor,
  and bounded (`field::WORK`). Where it is used up, the answer is "undecided",
  a search that is not exhaustive, or `Limit::Work`. Recurrences of order two
  with several parameters often end there.
- Saalschütz's theorem is not used for a sum whose length is a symbol: the
  written sum has no end for other values of the symbol.
- Convergence of a sum without a value is not stated with parameters, because
  special values can differ.
- Powers of irrational numbers such as `sqrt(2)^n`, and `exp(n)`, are not read.
- No case split is made for special values of parameters. "Divergent" and "none"
  are not said for them.
- Hypotheses of the theorems are not the weakest ones for series that end with a
  symbolic parameter, or for the binomial series at `z = 1`.
- The value of a theorem can have a gamma function in a denominator at a pole
  for special parameters, as Gauss's has for `c - a = 0`. The sum is zero
  there, and the written value is not defined, so the answer carries the
  condition that the argument is no pole: see the fifth open choice.
- A nested sum that starts before the outer one is read only with a rational
  body, and not at all where its body contains the outer index.
- Divergence of nested sums is not decided where leading terms cancel.
- `(a n + b)!` needs a small integer `a`, and a rational first value. Binomials
  with a symbolic upper index are not read from expressions.
- Products under a sum sign, sums with two indices, and Karr's full class with
  products over sums are not read.
- Closure properties of P-recursive sequences are not part of this.
