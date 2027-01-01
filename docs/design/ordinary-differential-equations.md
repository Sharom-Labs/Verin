# Ordinary differential equations

Status: the crate `crates/differential-equations` is tested and internal; **no
interface is decided**. It has no operation and no declaration, and the `verin`
crate does not link it. Lean checks nothing here. The questions at the end of
this page are open.

## What the crate does

An equation is an expression `F(x, y, y', …) = 0` in which symbols stand for
`y, y', …`. An answer is a list of families, each with

- a relation: explicit `y = g(x)`, implicit `e(x, y) = 0`, or a curve with a
  parameter;
- its arbitrary constants;
- the conditions under which it solves the equation;
- whether it is the general family, a singular solution that a division lost, or
  a particular one;
- the method, and the certificate data of the check.

The answer also says whether the families are all solutions. The claim holds on
each interval where the listed expressions do not vanish and the formulas are
defined, with constants of its own: `y = x |x|` solves `x y' = 2 y`, and `C x²`
gives it on either side of zero. The answer also says which candidates the check
could not decide, and what was tried with which result.

Parameters can need families of their own: `y' = a y (b - y)` has one formula for
nonzero `a` and `b`, another for `b = 0`, and the constants for `a = 0`. `pieces`
splits a piecewise formula into families, each with the condition of its piece,
and puts `b = 0` into the formula and the equation. Where a piece has no value,
as for `b = 0` in `(x + 3) y' = b (y + 1)²`, the answer lists `b` among the
expressions that must not vanish.

## The check

Every family passes `check::verify`, which knows nothing of the method. It
differentiates the family, puts it into the equation, and proves the residual to
be zero as an identity. Four sources give the conditions of the family:

| Source | Example |
| --- | --- |
| where the formula and its derivatives exist | `log(x + C)` needs `x + C ≠ 0` |
| where the equation is defined on the solution | `y' = 1/y` needs `y ≠ 0` |
| where the identity holds | `y = x²/4` solves `y' = √y` for `x ≥ 0` |
| where the value is real, for a real equation | `√(C - x²)` needs `C - x² ≥ 0` |

The identity is decided in a field of rational functions of independent parts:
exponentials of the terms of exponents, principal roots `t = b^(1/q)` with
`t^q = b`, and everything else as it is. Trigonometric and hyperbolic functions
are written with exponentials. A square root whose radicand is a square of other
parts is `±w`; the sign is taken from the facts and the conditions that already hold, and
the signs of the others for which the residual vanishes become the condition.
A zero is a proof by this check, not by Lean. Anything else goes to `simplify`
and `always`, and what remains undecided is reported as unproved, never as a
solution.

`check::Statement` keeps the identity for a certificate: the parts, the
relations of the roots, the sign choices, and the numerator and denominator. In
Lean it is `field_simp` followed by a `linear_combination` of the relations; the
derivatives come from the theorems that the derivative recorder cites. The check
does not prove completeness, and neither would this certificate.

## Algorithms

| Equation | Method | Source |
| --- | --- | --- |
| linear, rational coefficients | rational solutions; solutions with a rational `y'/y` from generalized exponents (Newton polygon); irreducible factors of every order; the rest by reduction of the order | `operator`, `linear::rational` |
| the same, order two | Kovacic's algorithm in the form of Ulmer and Weil, over the field of the coefficients | `kovacic` |
| the same, order three | symmetric squares of order two; the criterion of Singer and Ulmer with semi-invariants of degree 3, 4, and 6 | `third_order` |
| the same, order two, without Liouvillian solutions | Airy, Bessel, Whittaker, and Gauss after a change of the variable | `special`, `linear::special` |
| linear, constant coefficients, and Euler's | characteristic polynomial; one real form for each sign of a discriminant | `linear::characteristic` |
| linear, with a right side | a rational solution, otherwise variation of parameters | `linear::variation` |
| linear system, constant matrix | generalized eigenvectors over `ℚ(parameters)[t]/p(t)` | `constant_system`, `system` |
| linear system, rational matrix | hyperexponential and rational solutions, without a cyclic vector | `rational_system`, `variable_system` |
| order one | linear, Bernoulli, separable, homogeneous, shifted, `y' = g(y + k x)`, exact with integrating factors, Clairaut, Lagrange, Riccati by the linear equation, polynomial Lie point symmetries; curves where the slopes meet or are undefined, tried as singular solutions | `first_order` |
| order two and more, nonlinear | missing `y`, missing `x`, first integral, scaling | `higher_order` |
| linear, near a point | Frobenius series, with logarithms; separate, never tried by itself | `series` |
| linear, near any point | all formal solutions: exponential parts with fractional powers, and exponents | `formal` |

Initial and boundary values are a step of their own, `initial_data`. It solves
for the constants, checks each result again in the equation and at the points,
and says none, one, many, at least these, or not decided. "None" needs a
complete answer. "One" needs a complete answer or the theorem of Picard and
Lindelöf at the point, which is used only for functions known to have continuous
derivatives, not for `abs` or `sign`. Conditions of a formula that fail at the point, or hold
on one side of it only, do not exclude a solution: the count is then "at least"
or "not decided".

### Factoring

The minors of `d` rows of the Wronskian matrix of a right factor of order `d`
solve the exterior power of the companion system, and they are rational
multiples of the Wronskian `exp(∫ w)`. `operator::right_factor` finds all
hyperexponential solutions of that system, picks those that are minors
(Plücker's relations, a greatest common divisor of quadratics for a space of two
dimensions), reads the factor off, and checks it by division. So "there is none"
rests on Beke's argument and on the bounds of the next paragraph, over the field
of the coefficients: `D² - 2` is irreducible over `ℚ`. When the solutions for one
`w` have three or more dimensions and none of the pairs gives a factor, the
answer is "not decided".

`D⁴ - x` shows why the relations matter: its exterior square has the constant
solution `W₀₃ = -W₁₂ = 1`, which belongs to no factor.

### Systems

`rational_system::local` finds, for each slope `s ≥ 0` at a pole, a polynomial
whose roots contain the first coefficients of all solutions. The rows of the
system are polynomials in `φ = τˢ δ` with `φ τᵏ = τᵏ (φ + k τˢ)`. While the
matrix of their lowest terms is singular over `K(φ)`, a relation between the rows
replaces one of them by a row of higher order. This elimination (Abramov) does
what Moser's and Barkatou's reductions are used for, with one procedure for all
slopes and without a change of basis. The determinant may have more roots than
needed; that costs time and never loses a solution.

A claim over the field of constants becomes one over every larger field only when
all exponents are in the field and no conjugate points could differ. "Only zero
is Liouvillian" always needs the stronger one.

### Order three

Without factors over any field of constants, a Liouvillian solution makes the
group imprimitive or finite modulo scalars, and the finite primitive groups have
semi-invariants of degree 2, 4, or 6 (`A₅`; order 168; `A₆` and the groups in the
Hessian group). So no hyperexponential solution of the symmetric powers 4 and 6
proves that only zero is one. In the imprimitive case the polynomial of `y'/y`
is read off the semi-invariant of degree three. `third_order::satisfies_riccati`
checks it by computing `y⁽ⁱ⁾/y` modulo that polynomial, for an operator of any
order.

### Functions with a name

If `F'' = ρ(ξ) F`, then `z = (ξ')^(-1/2) F(ξ)` solves `z'' = r z` with
`r = ξ'² ρ(ξ) + (3 ξ''² - 2 ξ' ξ''')/(4 ξ'²)`. The polar parts of `ξ`, or of `ξ²`
for Bessel functions with odd poles, are integrated from `√r`; the constant and
the parameters solve linear equations. With three regular singular points the
exponent differences give Gauss's equation, and with a conjugate pair and
infinity they do after `ξ = (x - m)²/D`. Each form is compared with `r` as an
identity between rational functions.

Such solutions are in `Answer::special`, not among the families, because
another check carries them: the identity above, and the theorem that the named
function solves its equation. The derivative rules for these functions are
written for evaluation, in pieces, so that the general check cannot use them.
In Lean the missing step is that theorem for each function, composed with
`HasDerivAt.comp`.

| Example | Solutions |
| --- | --- |
| `y'' = x y` | `Ai(x)`, `Bi(x)` |
| `x² y'' + x y' + (x² - 1/9) y = 0` | `J(1/3, abs(x))`, `Y(1/3, abs(x))` |
| `(1 - x²) y'' - 2 x y' + (4/9) y = 0` | `₂F₁` in `(1 + x)/2` and `(1 - x)/2` |

No form is no proof. Not searched for: a gauge transformation `r₀ F + r₁ F'`, an
argument with even and odd poles at once, and arguments of a higher degree for
Gauss's equation.

### Formal solutions

`formal::formal_parts` follows the Newton polygon with Duval's coordinates
`τ = Tᵘ σᵉ`, so that each part stands for exactly its conjugates: the field grows
by a root `T` of the edge polynomial and not by an `e`-th root of it. The numbers
of conjugates times the multiplicities must add up to the order, which is checked.

### Statements on the real line

`real_line` says things about solutions without having them:

- the interval on which the solution of a linear problem exists and is the only
  one, up to the next real singular point;
- for `y' = f(x, y)` with a rational `f`, a rectangle with a bound `M` of `|f|`:
  one solution on `|x - x₀| ≤ min(a, b/M)`. `verify_rectangle` checks the numbers
  by the triangle inequality. The factor of `y'` must not vanish in it: a
  solution of `y y' = y` can stay at zero;
- for `y' = p(y)` whether the solution is constant, tends to a root, is
  unbounded for all time, or becomes infinite at a finite `x`;
- regular problems of Sturm and Liouville `-(p y')' + q y = λ w y`: the
  hypotheses decided exactly, all eigenvalues for constant coefficients with
  `y = 0` or `y' = 0` at the ends, bounds for each eigenvalue otherwise, and when
  the problem with a right side has exactly one solution. The list is complete
  because the function for the eigenvalue `n` has `n - 1` zeros.

Initial values use the first two: a count of one no longer needs an equation
that is defined everywhere.

References: J. J. Kovacic, *J. Symbolic Computation* 2 (1986), 3-43; F. Ulmer
and J.-A. Weil, *J. Symbolic Computation* 22 (1996), 179-200; M. Bronstein,
*Symbolic Integration I*, 2nd edition, 2005; E. Beke, *Math. Ann.* 45 (1894),
278-294; M. F. Singer and F. Ulmer, *J. Symbolic Computation* 16 (1993), 9-73;
M. van Hoeij, *J. Symbolic Computation* 24 (1997), 1-30 and 537-561;
S. A. Abramov, *J. Difference Equations and Applications* 5 (1999), 393-433;
M. A. Barkatou, *J. Symbolic Computation* 28 (1999), 547-567; M. Bronstein and
S. Lafaille, ISSAC 2002, 23-28; M. van Hoeij and Q. Yuan, ISSAC 2010, 37-44. The
modules name the theorems. No code of another system is followed.

## Tests

`tests/differential-equations` builds equations of each class from seeded random
numbers, many of them from a solution that was chosen first. Every family is put
back into its equation in floating point, apart from the exact check. An answer
that claims to be complete must go through random data of the equation, also at
small integers for the parameters, where formulas degenerate. Systems are built
from a matrix with known solutions, and their columns must be independent
wherever the conditions hold. Rectangles of existence, the long-time behavior,
and the bounds of eigenvalues are compared with solutions by the method of Runge
and Kutta. One equation of each class runs in the regular tier where it is cheap
enough, and the others in the slow tier.

## Limits of the work

Every method counts what it does and gives up at a limit, so that an equation it
does not solve ends after seconds at most, and the memory stays bounded:

- `field::parameters` counts the products of machine words for products, common
  divisors, and factorizations of polynomials in several variables. The cost of
  a common divisor is estimated from the degrees and the numbers of terms, and
  charged before the work. The estimate is no strict bound: it was fitted to the
  divisors that the tests need.
- `width` estimates the size of an expression over one denominator.
  `simplify`, `factor`, and other operations are refused above the limit.
- Parameters are varied for at most six functions: the determinants are
  expanded by minors.

A method that reaches a limit is listed among the attempts as "not found" or
"not proved", and the answer claims no completeness.

## Known limits

- Coefficients of linear equations of order two or more and of Riccati's
  equation must be rational in `x`; `exp(x)` in them is not treated.
- A characteristic polynomial, also that of Euler's equation, with an irreducible
  factor of degree three or more, as for `y''' = 2 y`: the formula in its roots
  is reported as unproved, because the check does not reduce such roots.
- `y'² = x y` and other powers of `y'` whose right side is a product under a
  root: only the singular solutions are found.
- Factoring is bounded: a system of minors has at most 30 components and 800
  undetermined coefficients. Above that the result says "not decided".
- An irreducible operator of order four or more gets no Liouvillian solutions
  and no claim that there are none.
- The imprimitive case of order three is found as the polynomial of `y'/y`, not
  yet as an expression; with a semi-invariant of degree four or six alone,
  nothing is claimed.
- Named functions are written only for real `x` and parameters, and a second
  solution `M_{κ,-μ}` or `₂F₁(…; 1 - λ; ξ)` only where `2 μ` or `λ` is known to be
  no integer. The region then has one solution instead of a basis.
- Statements on the real line need rational numbers as data and no parameters.
  Conditions of Robin's kind have neither eigenvalues nor bounds.
- Solutions of Kovacic's third case are found as the polynomial of `y'/y`, not
  yet as an expression.
- Exponents outside the field of the coefficients are not used for linear
  equations of order three or more.
- Parameters: that no solution exists is claimed only for equations without
  parameters. `y'' = (x² + a) y` has none in general and `x exp(x²/2)` for
  `a = 3`, and such special values are not searched for. A complete answer
  lists the expressions in the parameters that must not vanish.
- Real equations: a complete answer is claimed only when every real solution
  has real constants in the formula. `C √x` for `2 x y' = y` does not meet this.
- The symmetry search has `ξ` and `η` polynomial of total degree at most two.
- A method that offers several branches of a root loses its completeness claim
  when one of them is not proved.
- Initial values on an unevaluated integral are not imposed.
- `series` gives no series at irregular points: `formal` has the exponential
  parts and exponents there, not the coefficients of the series that follow.

## Shared algebra

`field` and `polynomial` begin as copies of private modules of
`verin-integration` (`ParameterField`, `ExtensionField`, `Polynomial`), with
factoring over an extension added. Two copies must not stay. The recommendation
is a small crate below both areas with the fields, polynomials over a field, and
linear algebra over a field.

## Proposed Python surface

Proposed only: no name or signature here is approved, and none of it exists.

```python
x = verin.symbol("x", domain=verin.reals)
y = verin.function("y")

answer = verin.solve_differential_equation(y(x).derivative(x, 2) - y(x), y(x))
answer.solutions        # the families, each with its constants and conditions
answer.is_complete      # whether no solution is missing

# y(0) = 1, y'(0) = 0
answer = verin.solve_differential_equation(
    y(x).derivative(x, 2) + y(x), y(x), initial={0: [1, 0]}
)
answer.count            # one, none, many, at least, or not decided

# y' = A(x) y
verin.solve_differential_system(matrix, x)
```

It depends on questions 1, 2, 3, 9, and 13 below.

## Open questions

Each has options and a recommendation; none is decided.

1. **The unknown function.** (a) An applied function `y(x)` with its
   `derivative`; (b) symbols for `y, y', …`, as inside; (c) a dedicated equation
   value. Recommended: (a) for users and (b) inside. This waits for unapplied
   functions and derivatives of an unknown function.
2. **The operation.** (a) `solve` recognizes an unknown function; (b) an
   operation of its own. Recommended: (b), because constants, conditions, and
   initial values have no place in the result of `solve`.
3. **The result.** (a) A value with the families and accessors; (b) the best
   explicit solution only; (c) a set of functions. Recommended: (a), with the
   general, singular, and particular families told apart.
4. **Arbitrary constants.** (a) Fresh symbols; (b) indexed symbols `C₁, C₂`
   reserved by the result; (c) names the caller gives. Recommended: (b), with
   (c) as an option.
5. **The domain of the constants and of `y`.** (a) Real when `x` and `y` are
   real; (b) always complex; (c) stated by the caller. Recommended: (a), which
   the crate does.
6. **Constants and intervals.** A family holds on each interval separately, and
   its constants may differ between them. (a) Say so in the documentation; (b)
   return the intervals. Recommended: (a) first.
7. **Cases by a sign.** For `y'' = a y`: (a) one family for each sign, with its
   condition; (b) one piecewise value; (c) the complex form. Recommended: (a).
8. **Implicit and parametric solutions.** (a) Return them as they are; (b) only
   on request. Recommended: (a), after the explicit ones.
9. **Initial and boundary values.** (a) An argument of the operation; (b) a
   separate operation on the result; (c) both. Recommended: (c), with one
   implementation.
10. **No solution and not decided.** (a) Fields of the result; (b) an
    unevaluated result; (c) an error. Recommended: (a), since the attempts and
    the proof that none exists are information.
11. **Unproved candidates.** (a) Return them marked as unproved; (b) only count
    them; (c) drop them. Recommended: (a), apart from the solutions.
12. **Series.** (a) A method of the same operation; (b) an operation of its own
    that returns a series with a remainder. Recommended: (b).
13. **Systems.** (a) The same operation with a list of equations; (b) a matrix
    form. Recommended: (a), which reads the matrix itself.
14. **Choosing a method.** (a) The same `method` argument as `integrate`; (b)
    none. Recommended: (a).
15. **The shared crate** of [Shared algebra](#shared-algebra), and its name.
16. **Solutions in named functions.** (a) Among the families, with their own
    kind of certificate; (b) apart, as now. Recommended: (a) once the
    certificate of a theorem about a function can be stored next to an identity.
17. **Statements without a solution.** (a) Part of the answer for initial values;
    (b) operations of their own. Recommended: (a) for existence and uniqueness,
    (b) for eigenvalue problems.
