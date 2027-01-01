# Real inequalities

Exact answers to polynomial inequalities over the real numbers: is there a solution, does it
always hold, for which parameters, how small and how large. The crate is
`crates/real-inequalities`.

**Status (2027-01-01): built and tested, not linked.** There is no public operation, and the
`verin` crate does not depend on this one. How it was tested is under [Checks](#checks). Every name
on this page is **proposed**.

## Rules

- **Nothing runs unasked.** No construction, no condition, and no other operation calls this
  crate. `.always()` and `.sometimes()` keep their quick answers.
- **Fixed limits.** Each search counts its steps (`Limits`) and stops at a fixed number, so the
  answer doesn't depend on the machine. Arithmetic with polynomials is counted before it begins,
  by an estimate from the sizes of its operands and result (`Limits::polynomial_work`, one unit is
  about a nanosecond); that bounds the memory as well. An answer is yes, no, or undecided with the
  limit reached.
- **Checked answers.** A solution and a refutation are checked before they are returned; one that
  fails gives "undecided" (`Limit::CertificateRejected`), never an answer. What the check is worth
  differs, see [below](#which-claims-rest-on-what). Nothing here is checked by Lean yet, and
  nothing is marked as proved.
- **No floats.** Algebraic coordinates are exact.

## Interface of the engine

| Function | Answer |
|---|---|
| `sometimes(formula, …)` | `Existence::Possible(witness)` or `Impossible(refutation)` |
| `always(formula, …)` | `Always::Holds(refutation of the negation)` or `FailsAt(witness)` |
| `eliminate_quantifiers(problem, …)` | an equivalent condition on the free variables |
| `solution_intervals(problem, variable, …)` | the solutions in the one free variable, as intervals |
| `optimize(objective, condition, …)` | the least or greatest value, and where it is taken, or that it is only approached |
| `project_linear(formula, …)` | the shadow of a polyhedron |
| `read_condition(ctx, condition, variables)` | the condition as a `Statement`: where it is defined, and where it holds |

A `Formula` is a combination by "and" and "or" of sign conditions on integer polynomials. A sign
condition is a polynomial with a set of signs, so `≤`, `≠`, and negation need no cases of their
own.

## Steps

1. **Smaller questions.** The linear parts alone may contradict. An equation `c·x + r = 0` with
   a nonzero *number* `c` gives `x` and needs no condition. When `c` depends on other variables,
   the equation is not used here, since that would split the question; virtual substitution does
   it with its conditions. Parts that share no variable are decided apart.
2. **Linear conditions, any number of variables.** The simplex method for bounded variables of
   Dutertre and de Moura (2006), with infinitesimals for strict inequalities and Bland's rule.
   Each `≠` is tested alone, which is enough because a convex set inside a finite union of
   hyperplanes lies in one of them. The shadow is found by Fourier and Motzkin's elimination, and
   conditions that follow from others are dropped.
3. **Virtual substitution**, for variables in which every irreducible factor has degree at most
   two (Loos and Weispfenning 1993, Weispfenning 1997).
4. **Cylindrical coverings** (Ábrahám, Davenport, England, and Kremer 2021), for the question
   whether a solution exists. Used first for up to three variables, otherwise for what is left
   after step 3.
5. **Cylindrical algebraic decomposition** with Lazard's projection and lifting, for quantifier
   elimination, and where step 4 meets a polynomial that vanishes on a whole line. Cells are
   visited only until the truth is settled (Collins and Hong 1991). When all conditions are open
   and all quantifiers are "exists", only cells of full dimension are visited. The condition on
   the free variables is read off the signs of the projection factors; if they don't tell a cell
   that holds from one that fails, derivatives are added. By Thom's lemma that is enough, except on a
   line on which a factor vanishes, which takes three free variables; there the answer can stay
   undecided (`Limit::VanishingPolynomial`).

**Points.** A coordinate is rational, or the one root in an interval of a polynomial whose
coefficients are polynomials in the coordinates before it. Signs come from rational enclosures.
Whether a value is zero is decided by a greatest common divisor over the coordinates before
(Della Dora, Dicrescenzo, and Duval 1985). No primitive element is computed.

**Least and greatest values.** With `t = p / q` and the condition `q ≠ 0`, the values form
intervals in `t`, and the lowest (or highest) one ends in the answer. The end is then confirmed
by two separate questions: a point where the value is taken, and a refutation of "the value lies
beyond". Linear problems use the simplex method and give multipliers.

## Which claims rest on what

| Claim | Rests on | Checked by | Label | For Lean |
|---|---|---|---|---|
| a solution, rational | nothing else | the values are put in, by separate code | true or false | arithmetic |
| a solution, algebraic | the greatest common divisors over the coordinates | signs at the point; one root per interval by Sturm's theorem | true or false | `intermediate_value_Ioo`, and `sturmDistinctRoots` in `lean/Verin/Rules/RootIsolation.lean` |
| no solution, linear | nothing else | one sum of multiplied inequalities | `Valid` | what `linarith` checks: `add_pos_of_pos_of_nonneg`, `mul_nonneg`, `ring` |
| the same after an equation was used | the substitution | the substitution is repeated | `Repeated` | the same |
| a bound, linear | nothing else | the identity `f = m + Σ λᵢ gᵢ` | | the same |
| no solution, covering | McCallum 1998, Theorem 2 | a replay of the recorded values, without search | `Repeated` | delineability, which Mathlib lacks |
| no solution, substitution | the test points are enough | the substitution is repeated, and what is left is checked | `Repeated` | for degree two: the quadratic formula and the sign rules, by cases |
| no solution, decomposition | McCallum, Parusiński, and Păunescu 2019, Theorem 5.1 | nothing | `NotCheckable` | the same theorem |
| an equivalent condition | steps 3 and 5 | nothing | | |
| a value is approached but not taken | step 5 (linear problems: density of a convex set in its closure) | that it is a bound is checked | | |

`Repeated` means that the check uses the same resultants, factors, roots, and substitutions as the
search. A fault in those would go unseen.

McCallum's theorem asks for a constant *order* of the discriminant on the cell below, and the
covering only records polynomials with constant *signs*. For irreducible factors the one gives the
other, by induction over the variables and in any number of them. The argument is written out in
`covering/characterization.rs`. It uses the discriminant and the coefficients of every polynomial
of a cell, so none may be left out to save work.

The check of a covering is a replay: it trusts neither the order of the search nor the intervals
found, but it uses the same root isolation, resultants, and factorization. It is weaker than the
multipliers, which need only additions.

## Conditions

- The variables are real. `read_condition` takes only symbols whose domain is exactly `Reals`:
  a solution found for an integer or a positive symbol need not be one.
- A rational function is not canceled when it is read. Each denominator gives a condition, which
  is kept in `Statement::defined`, and the guards of the expression join it.
- `Statement::holds` is false where the condition is undefined. "Always, where it is defined" is
  `holds_where_defined()`. That is the meaning `.always()` has now: `(x/x = 1).always()` is true.
- The parts of "and" and "or" must all be defined. This is stricter than reading from left to
  right.

## Python surface (proposed)

```python
x, y, a = symbols("x y a", domain=Reals)

((x**2 + y**2 < 1) & (2*x*y > 1)).decide_sometimes()   # False, with a certificate
(x**2 + a*x + 1 > 0).eliminate_quantifiers(for_all=[x])   # a**2 < 4
(x**4 + x).minimum(x)                # value root((#1 ↦ 256·#1³ + 27), 0), and where
(x / (x**2 + 1)).maximum(x)          # 1/2 at x = 1
```

A mistake to expect: `(x**2 > 2).decide_sometimes()` with a symbol whose domain is `Integers` is
refused, not answered over the reals.

## Open choices

1. **How to ask.** Separate operations, or `c.always(method="complete")`. Recommended: the
   keyword, since the question is the same and only the effort differs; the result stays `True`,
   `False`, or `Unknown`, and the certificate goes into the recording.
2. **Names** `minimum` and `maximum` although the value may only be approached. Recommended: keep
   them, and let the result say `is_attained`.
3. **Undefined points** in quantifier elimination. Recommended: return the condition where the
   input is defined, with the definedness as a separate part.
4. **Symbols with smaller domains.** Positive symbols could add their condition. Recommended:
   yes, for intervals with rational ends; integers stay refused.
5. **An answer without a certificate** (decomposition only). Recommended: return it, marked as
   resting on the engine, as other unproved answers are.

## Limits of this version

- Coefficients are rational. `√2·x > 1` needs a further variable with its equation; the reader
  doesn't do that yet.
- Equations don't reduce the projection in step 5 beyond what step 1 does.
- There is no certificate by sums of squares. A positive polynomial in many variables is better
  served by one; the seam is `Reason`, which would get another case.
- Decomposition is doubly exponential in the number of variables. Three variables of degree two
  to four are realistic, more only when substitution removes some.
- Coordinates over several algebraic ones are narrowed by bisection, which is slow for many
  digits. Newton's method over the coordinates before would help.
- Shared later: systems of polynomial equations could supply triangular systems as coordinates,
  and `solve` for inequalities in one variable could use `solution_intervals` in place of its own
  sign chart.

## Checks

The crate's own code was compared with other ways to decide the same question. All counts are for
the state described here.

- **Is there a solution?** 100,000 random formulas in one variable, 20,000 in two, 1,500 in three,
  and 3,300 in three and four variables whose polynomials vanish on a line. Each was decided with up
  to four selections of methods, which had to agree.
- **Quantifier elimination:** 11,250 random formulas in two and three variables, compared at a grid
  of parameters that includes the borders. On the line over each of them the truth was found separately, by
  Sturm sequences, at every root and between the roots. 4 were undecided.
- **Known solutions:** 7,000 systems built around an algebraic point.
- **Equivalences:** 1,800 formulas that were renamed, negated, split into cases, multiplied by
  positive polynomials, or given another variable.
- **Intervals and extremes:** 6,000 and 1,500 random problems; 2 were undecided.
- **Linear problems:** 4,000 systems in three and five variables; 6 projections were undecided.
- **Another system:** a commercial computer algebra system confirmed 16,574 answers (existence,
  elimination, intervals, and extremes) as equivalent over the reals. It contradicted none, and gave no answer for 325.

No wrong answer was found. One fault came up: the linear projection of an unsatisfiable formula was reported
as "not linear". To see whether the comparisons would notice a fault, 26 faults were put into a copy
of the crate one at a time, such as a missing resultant, a wrong strict bound, or a neglected
sign. The tests in `tests/real-inequalities`, a compact form of the comparisons, notice 24 of them,
most only in the slow tier. The other two led to no wrong answer in any comparison: one drops
knowledge of a zero, so that the sign stays undecided, and one removes a stop that is more careful
than three variables need.

Trust is thinnest where the counts are small: four variables (300 formulas), and points with
three algebraic coordinates over each other (a few tests).
