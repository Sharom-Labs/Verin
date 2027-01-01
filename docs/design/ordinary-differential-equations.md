# Ordinary differential equations

Status: algorithms written in `crates/differential-equations`, not compiled or
tested yet; **no interface is decided**. The crate has no operation and no
declaration, and the `verin` crate does not link it. The questions at the end of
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
gives it on either side of zero. The answer also says which candidates the check could not
decide, and what was tried with which result.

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
A zero is a proof. Anything else goes to `simplify` and `always`, and what
remains undecided is reported as unproved, never as a solution.

`check::Statement` keeps the identity for a certificate: the parts, the
relations of the roots, the sign choices, and the numerator and denominator. In
Lean it is `field_simp` followed by a `linear_combination` of the relations; the
derivatives come from the theorems that the derivative recorder cites. The check
does not prove completeness, and neither would this certificate.

## Algorithms

| Equation | Method | Source |
| --- | --- | --- |
| linear, rational coefficients | rational solutions; solutions with a rational `y'/y` from generalized exponents (Newton polygon); factors of order one from the left and right, by the adjoint; the rest by reduction of the order | `operator`, `linear::rational` |
| the same, order two | Kovacic's algorithm in the form of Ulmer and Weil, over the field of the coefficients | `kovacic` |
| linear, constant coefficients, and Euler's | characteristic polynomial; one real form for each sign of a discriminant | `linear::characteristic` |
| linear, with a right side | a rational solution, otherwise variation of parameters | `linear::variation` |
| linear system, constant matrix | generalized eigenvectors over `ℚ(parameters)[t]/p(t)` | `constant_system`, `system` |
| order one | linear, separable, Bernoulli, homogeneous, shifted, `y' = g(y + k x)`, exact with integrating factors, Clairaut, Lagrange, Riccati by the linear equation, polynomial Lie point symmetries | `first_order` |
| order two and more, nonlinear | missing `y`, missing `x`, first integral, scaling | `higher_order` |
| linear, near a point | Frobenius series, with logarithms; separate, never tried by itself | `series` |

Initial and boundary values are a step of their own, `initial_data`. It solves
for the constants, checks each result again in the equation and at the points,
and says none, one, many, at least these, or not decided. "None" needs a
complete answer. "One" needs a complete answer or the theorem of Picard and
Lindelöf at the point. Conditions of a formula that fail at the point, or hold
on one side of it only, do not exclude a solution: the count is then "at least"
or "not decided".

References: J. J. Kovacic, *J. Symbolic Computation* 2 (1986), 3-43; F. Ulmer
and J.-A. Weil, *J. Symbolic Computation* 22 (1996), 179-200; M. Bronstein,
*Symbolic Integration I*, 2nd edition, 2005. No code of another system is
followed.

## Known limits

- Factoring finds factors of order one on either side. A factor of order two in
  an operator of order four or more is not searched for, and the result then
  says "not decided".
- Solutions of Kovacic's third case are found as the polynomial of `y'/y`, not
  yet as an expression.
- Exponents outside the field of the coefficients are not used for linear
  equations of order three or more.
- Parameters: that no solution exists is claimed only for equations without
  parameters. `y'' = (x² + a) y` has none in general and `x exp(x²/2)` for
  `a = 3`, and such special values are not searched for. A complete answer
  lists the expressions in the parameters that must not vanish.
- Real equations: a complete answer is claimed only when every real solution
  has real constants in the formula. `C √x` for `2 x y' = y` and complex roots
  of a characteristic factor of degree three or more, as for `y''' = 2 y`, do
  not meet this.
- The symmetry search has `ξ` and `η` polynomial of total degree at most two.
- A method that offers several branches of a root loses its completeness claim
  when one of them is not proved.
- Initial values on an unevaluated integral are not imposed.
- Singular points at infinity and irregular points have no series.

## Shared algebra

`field` and `polynomial` begin as copies of private modules of
`verin-integration` (`ParameterField`, `ExtensionField`, `Polynomial`), with
factoring over an extension added. Two copies must not stay. The recommendation
is a small crate below both areas with the fields, polynomials over a field, and
linear algebra over a field.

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
