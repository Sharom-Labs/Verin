# Solving

Includes the solve-surface additions. The approved parts come from the symrs
`Solution` and `Case` pages and the decision of 2026-12-17 (no `SolutionNotFound`,
no `partial_result`: an unsolved region is a case holding the unevaluated `solve(...)`).
Everything marked **proposed** needs approval; the names are listed in
[open questions](open-questions.md#solve-as-built-2026-12-17).

## The value

`solve(equations, unknowns, method="auto", …)` returns one value, a `Solution`, whatever the
input. In the engine it is a node (**proposed** head `solution`):

```
solution(tuple(equations…), tuple(unknowns…), cases)
```

- `equations` are the input equations, as given.
- `unknowns` are the symbols solved for, in the caller's order. Every member of a set is a
  value (one unknown) or a tuple in this order.
- `cases` is a set, when one case holds for every parameter value, or a piecewise value of
  sets, `Piecewise((set₁, condition₁), (set₂, condition₂), …)`, whose conditions on the
  parameters cover every value without overlap. The generic case comes first
  (`a ≠ 0: {1/a}`, then `a = 0: {}`), as in the approved example.

The sets are (heads **proposed** except `FiniteSet` and `Interval`, approved types, and lowercase `union`, approved 2026-12-19 with the set methods in [expressions and types](expressions-and-types.md)):

| Set | Meaning |
|---|---|
| `FiniteSet(v₁, …)` | Finitely many solutions, in a fixed order; `FiniteSet()` is the proved empty answer ("no solution" is not a failure). |
| `ImageSet(element, s₁, …, where=)` | `element` for every value of the symbols `sᵢ` in their declared domains: a family. A symbol that is an unknown is a free unknown (`x + y = 1` gives `ImageSet((-y + 1, y), y)`); any other is introduced by the solver (`sin(x) = 0` gives `ImageSet(_0·π, _0)` with `_0 ∈ ℤ`). |
| `union(set₁, …)` | Several parts: finite sets merge into one, empty sets drop. |
| `solve(equations, unknowns)` | **Proposed:** the unevaluated `solve`, standing for the solutions no method found in that region. |

Definedness conditions on the parameters alone (`y ≠ 0` for `(x + 1)/y = 0`) are guards
on the whole value, not cases: `FiniteSet(-1)  [y ≠ 0]`.

### Why this representation

- One node with the input inside keeps every accessor a structural read and lets the
  checker re-derive the claim from the value alone.
- Cases reuse `Piecewise` (ordered, conditions decided by the same machinery,
  `is_complete` already reads its branches) instead of a new case node.
- Sets are expressions, so a solution set composes with everything else (printing,
  substitution, storage, the C API) with no new value kinds.
- Considered and not built: a `Case` node per case (duplicates `Piecewise`); a Python-side
  `Solution` object holding Rust data (the C API could not reach it); `ConditionSet`
  (an implicit relation is not needed until ODEs; the unevaluated `solve(...)` covers the
  unsolved part).

### Implicit relations (approved 2026-12-19)

When a method proves a relation but cannot isolate the unknown, the solution set holds
an `ImplicitRelation(relation, unknowns, …)` (a type) with its domain obligations: for
`(f(x) + 1)·f′(x) = x`, the relation `(f + 1)² = x² + C`. `case.explicit()` returns a
`Solution`, so isolation can split one case into several (here the ± branches, each with
its validity condition), keeps already explicit branches, and keeps proved relations it
cannot invert. A complete implicit characterization is distinct from an incomplete
inversion. Constant and singular solutions (`f = -1` where it solves the equation) are
kept as their own cases, never lost by dividing. C shares `verin_solution_explicit` on
the single-case solution value.

### Solution regions (approved 2026-12-19)

The returned function keeps its domain guard, so an extracted formula never escapes its
region. Each case also reports where it holds: `sol.cases[0].region[x]` (C
`verin_solution_region` on a single-case solution). For `f′ = 1/x`, `f(1) = 0` the region
is `x > 0`: data at `x = 1` does not fix the constant on `x < 0`. Disconnected components
get independent constants. Boundary problems with several points stay unevaluated until
their constraints are specified; invalid input raises.

### Curves and image sets (approved 2026-12-19)

A positive-dimensional solution with a proved parametrization is
`ImageSet(element, t, where=condition)` (a type, subclass of `SetExpression`): `x·y = 1`
gives `ImageSet((t, 1/t), t, where=t.not_equal_to(0))`. The parameter is an ordinary
declared symbol with its domain; `where=` restricts it further. Coverage that is not
proved stays an unevaluated `solve(...)`. C: options on `verin_image_set`. `ConditionSet`
is deferred until a consumer needs a native locus and a rule separates an exact
characterization from echoed input. `Family` was considered and not chosen.

For a rational polynomial graph `p(t)·y + c = 0` with `c ≠ 0` constant,
there are no points over a zero of `p`. At every other parameter value the
unique point is `(t, -c/p(t))`. This justifies the restriction `p(t) ≠ 0`
without enumerating roots of `p`. The implementation retains the given
coordinate and its declared domain when it can prove that the formula lands
in the other coordinate's domain. It does not infer coverage for a general
polynomial curve from having found some points.

### Unsolved regions (approved 2026-12-17)

A region no method handles holds the unevaluated `solve(...)` under its case's condition.
Nothing raises: `x - cos(x)` gives `solve((x - cos(x) = 0,), (x,))`, `x·cos(x) - x²` gives
`union(FiniteSet(0), solve((x - cos(x) = 0,), (x,)))`, and `is_complete` is false. Invalid
input still raises `InvalidArgument`: a disjunction, an
unknown that is not a symbol, missing unknowns with several symbols, a misspelled method
(with a suggestion).

## Methods

`method=` picks how, never what. A method that does not apply leaves the equations
unsolved (**proposed**; the symrs page says it raises, which predates the 2026-12-17
decision).

| Method | Status | What it does |
|---|---|---|
| `"auto"` | approved | Picks per equation shape, as below. |
| `"gauss"` | approved | Gauss–Jordan elimination of the augmented matrix. All-number coefficients: exact elimination here, fraction-free (Bareiss updates on every other row, one division per entry at the end) for dense rows, sparse rational rows otherwise. Symbolic coefficients: the linear-algebra area's `row_reduce`, whose pivot guards `p ≠ 0` become the case split. Columns with number coefficients are ordered first so their pivots need no case (`a·x + b - 3·x - 5` for `a, b` leaves `a` free, as approved). |
| `"groebner"` | approved | A lexicographic Gröbner basis: a constant means no solution; positive-dimensional polynomial graphs become families by substituting coordinates with constant nonzero pivots in the basis (other varieties stay unsolved); otherwise triangular back-substitution from the last unknown's polynomial, with shape position (`xᵢ = −rᵢ(xₙ)/αᵢ`) read directly. |
| `"polynomial"` | **proposed** | One polynomial in one unknown: rational coefficients through `all_roots` (`real_roots` for a real unknown), so rational roots, binomial radicals, and `root(…)` values; symbolic coefficients through the leading-coefficient cascade (degree 1 by division, degree 2 by the quadratic formula with discriminant cases, higher left unsolved). |
| `"inverse"` | **proposed** | One function of the unknown (`exp`, `log`, `sin`, `cos`, `tan`, and exponentials `exp(kᵢ·u)` as powers of `exp(u)`): solve the polynomial in a stand-in, then invert with every branch (`exp(x) = a` is `log(a) + 2πin`, `n ∈ ℤ`, for complex `x` and `a ≠ 0`; `log(a)` where `a > 0` for real `x`; `sin`/`cos` give two families, with the special values `0, ±1` as one). |
| `"lu"` | approved | Row-pivoted LU, then forward and back substitution, including rectangular systems and free columns. An undecidable pivot or consistency check leaves a residual problem. |
| `"resultant"` | approved | Two unknowns with rational polynomial coefficients. Project by a resultant, then solve the original equations in each fibre. A bounded search tries other equation pairs when the first shares a factor. A linear equation with invertible leading coefficient on the projection gives a unique lift directly. Every candidate from a pair is checked in the full system; a vanishing resultant alone never proves existence. |
| `"separable"` | approved | For `y′ = p(x)y` or `y′ = p(x)` with rational polynomial `p`, use the polynomial primitive `P`: `y exp(−P)` or `y − P` is constant. No division by `y`, so zero is retained. Other flows stay unsolved. |

What `"auto"` does, in order: equations without unknowns become conditions (decided ones
drop or empty the answer); equations sharing no unknowns are solved apart and combined
(finite products, every combination of cases) unless the system is linear; linear systems
go to `"gauss"` (or `"lu"` when Gauss is excluded); one polynomial in one unknown to `"polynomial"`; polynomial systems
eliminate an unknown that appears linearly with a number coefficient (substitute, solve
the rest, back-substitute), else go to `"groebner"` when there are no parameters; fractions
solve their numerators and drop members where a denominator vanishes (denominators of
parameters alone become definedness guards); one radical equation with rational
coefficients goes to algebraic elimination; products solve each factor (a member is kept
only where the whole product is defined); one function of the unknown goes to `"inverse"`.
Anything else is unsolved.

Symbolic special cases (a pivot or leading coefficient that may vanish) are solved again
with the parameter substituted, to depth 3, when the factor is linear in a parameter with
a number coefficient (`a = 1` in `a·x + y = 1 ∧ x + y = 2`); otherwise the special case is
unsolved. A substitution that makes an equation undefined gives an empty case.

### Domains

Solutions follow each unknown's declared domain (default `Complexes`), whichever method
finds them: polynomials, elimination, or inverse functions. A real unknown gets
the real roots of a rational polynomial directly, the quadratic formula's discriminant
cases (`> 0`, `= 0`, `< 0`) for real coefficients, and `log` only for a positive value.
Other domains keep the members the facts decide; one undecided member splits the case into
`v ∈ D` and its negation; a family whose membership is undecided is unsolved.

### Radical equations

Automatic solving uses successive resultants to project a univariate equation
with rational coefficients and rational powers onto the original unknown. Fresh variables
stand for the radicals, with inner radicals eliminated last. The projected polynomial may
also vanish for the wrong branches or at poles, so every candidate is substituted into the
original system and checked exactly, including definedness and domain restrictions.
A conjunction only needs one equation to provide a finite candidate set, but a member
must satisfy every conjunct. An undecided candidate stays in a residual solve that
preserves all original equations and restricts them to the remaining candidates.
Equations with symbolic coefficients, identically zero projections, and projections
above the elimination budget cannot produce a candidate set by this method. No new
`method=` name or evidence level is introduced.

### Linear equations over the integers

With every unknown declared or requested in `Integers`, automatic solving
clears rational coefficient denominators and intersects an integer lattice
with each linear equation. Bézout column updates are changes of integer
coordinates with determinant one; a pivot that does not divide its right-hand
side proves the set empty. The remaining lattice coordinates are independent
introduced integer symbols. The engine substitutes the resulting affine
expressions into the original equations and checks exact zero before returning
a family. Symbolic coefficients and unsupported domain restrictions remain
unevaluated.

### Binary quadratic equations over the integers

Automatic solving supports bounded definite binary quadratics with integer
coefficients, including cross terms and translations. Nonnegativity of the
slice discriminant bounds one coordinate; an integer square root and an exact
divisibility test enumerate the other. Each point is substituted back.

For `x² − D y² = ±1` with positive nonsquare `D`, continued fractions find the
fundamental unit. Its integer powers, and the norm-negative unit coset when
it exists, give the two signs of the family. Unit inversion and multiplication
preserve integer coefficients in `Z[√D]`. An exact symbolic substitution
checks the norm of the family for an arbitrary nonzero unit value, before
installing the powers and the introduced integer index. The same construction
works when the equation is scaled or its coordinates are swapped.

Other indefinite forms, degenerate conics not already handled by polynomial
substitution, and cases exceeding the coefficient, enumeration, or
continued-fraction budget remain unevaluated.

## Qualified problems

- `domain=` narrows, never changes, the declared domain. Pass a mapping from unknowns to sets, or a set for one unknown in Python. A detected empty intersection raises. Real branches are solved over the reals; other restrictions test membership. Undecided candidate tests split the current condition into `c ∧ test` and `c ∧ ¬test`; the cases therefore stay exhaustive and disjoint. Too many branches leave the problem unsolved.
- Conjunctions can include `≠` and real order comparisons. On a family with one free real coordinate, rational-coefficient polynomials give a sign chart, including irrational real roots. Compare cuts by refining guaranteed algebraic enclosures until they separate, then sample exactly at a rational between cuts. Continuity fixes the sign in the open cells and at any boundary where the polynomial does not vanish; isolated real roots give the exact zeros. Adjacent accepted cells form interval-domain `ImageSet`s; isolated points are finite members. Unsupported constraints stay in the residual statement.
- `for_all=x` matches polynomial coefficients in an independent real or complex symbol, including rational identities where defined with a nonzero rational-coefficient polynomial denominator. Vanishing on this infinite domain is equivalent to all coefficients vanishing.
- `given={f(0): 1}` fixes the integration constant at one rational initial point with rational value. Without it the family ranges over the codomain. `over={x: Interval(0, 1)}` guards the returned function on the specified region; an initial point known to be outside raises. Other boundary problems stay unevaluated.
- `modulus=m` seeks canonical integer residues `0 ≤ x < m` for positive integer `m`. Automatic solving handles linear systems with integer coefficients for prime or composite moduli. Bézout reduction computes the solution lattice, and enumeration of its distinct residue cosets gives the finite set without scanning the full residue space. Every returned tuple is substituted into the original congruences. Nonlinear or symbolic congruences and residue sets above the enumeration budget remain unevaluated with the residue range intact.
- `method=` takes a name or a list (approved 2026-12-19), with the same meaning as in
  `simplify`: a list is the set automatic selection may use; order and overlap never matter.
  An empty list, an unknown name (with a suggestion), or an exclusion that leaves nothing
  raises `InvalidArgument`; a valid pinned method that does not apply returns the unsolved
  remainder. C takes a counted list of names. No ordered fallback. Python, Rust, and C expose this selection through the shared declarations.
- `method_exclude=` removes names after selection (Python: a name or iterable of names). Removing every choice raises. An inapplicable remaining method does not change the problem.
- The unqualified polynomial certificate does not certify a qualified problem.

## Accessors

Operations (all **proposed** names, Rust and C through the declarations; Python wraps them
as the approved accessors):

| Python (approved) | Engine operation | Returns |
|---|---|---|
| `sol.cases` | `solution_cases` | `[[condition, the case alone as a Solution], …]`; Python builds `Case` objects |
| sequence (`len`, `iter`, `[i]`, unpacking) | `solution_values` | The finite solutions, each the unknowns' values; raises for an infinite answer, cases, or an unsolved part |
| `sol.solution` | `solution_values` | The one solution (a value, or a dict); raises with the actual count |
| `sol.solution_set` | `solution_set` | The set, or the piecewise value of sets |
| `sol.general_solution` | `solution_general` | The one family (a value, or a dict of the solved unknowns) |
| `sol.free_unknowns` | `solution_free_unknowns` | Unknowns an `ImageSet` ranges over |
| `sol.introduced_symbols` | `solution_introduced_symbols` | The solver's symbols an `ImageSet` ranges over |
| `sol.is_finite` | `solution_is_finite` | `True`, `False`, or `None` (unknown: part unsolved, or a family whose `where=` holds more than `≠` conditions and may leave finitely many members) |
| `sol.is_complete` | `is_complete` (existing) | No part is the unevaluated `solve(...)` |
| `sol.definedness` | `solution_definedness` | The guards, as one condition (`true` when none) |
| `sol.when(c)` | `when` | The cases compatible with `c`: refuted ones drop, proved ones take `c` as their condition, others join it |

`Case` has the same accessors (on its one-case solution) plus `.condition`. Python's
`Expression.solve(*unknowns, method=...)` takes the unknowns positionally, as approved.
`Solution.explicit()` preserves already explicit branches and unresolved regions; no implicit relations are produced yet. `SolutionShapeError` (an `InvalidArgument`) reports incompatible reads such as iterating a family or requesting a unique value from several cases.
Not built: `form=`, `algebraic=`, `partial=` (no longer needed).

## Certification

Certificate kind `solution_set`, checker `substitute_solutions`, payload
`[equations, tuple(unknowns), result]`. The [extracted checker](checker-extraction.md#solutions-checkerssolutionsrs-extracted)
proves set equality for a single rational polynomial in one complex unknown
with an unconditional finite set of exactly evaluable roots. It verifies
substitution, pairwise nonzero differences and a Bézout certificate for the
count `deg p − deg gcd(p, p′)`. Fewer members than that count refute the claim.

| Result of checking | Evidence |
|---|---|
| Defined, distinct roots and proved complete count | `VerinProved` |
| Members only: exact residual, checked case cofactors, or samples | At most `NumericallyChecked` (completeness unchecked) |
| Unreadable part or empty answer without a count | `Unsupported` |
| Witnessed undefined or nonzero residual under the case | `ClaimRefuted` |

The following are the **methods' arguments** for completeness, not additional
checker proofs:

| Method | Complete because |
|---|---|
| `"gauss"` | Elimination is equivalence; pivots that may vanish are cases. |
| `"polynomial"` (rational) | `all_roots`/`real_roots` return every root (degree count, checked). |
| `"polynomial"` (symbolic) | The cascade covers every leading-coefficient case; the quadratic formula's cases cover the discriminant. |
| `"groebner"` | The lex basis has the same solutions; every root of the last polynomial is extended. |
| `"inverse"` | Every branch of the inverse, with the integer families. |
| fractions, products, blocks | Each part complete; members are dropped only where the equation is undefined. |

Independent [Lean replay](certification.md) can also certify individual
answers when it proves completeness, not merely substitution.

## Workloads

SymPy's `benchmarks/solve.py` solve classes, unblocked (24 workloads in
`benchmarks/workloads/sympy-benchmarks-solving.json`). `linsolve` is `method="gauss"`.
Expected results are stored, never recomputed by SymPy.
Verin also gives the `y = 0` case of `TimeRationalSystemSymbol`, which SymPy drops.
Not unblocked: `TimeSolveLinSys189x49` (a ring-level API), `TimeSparseSystem`'s matrix
forms (`linear_eq_to_matrix`, `linsolve` of a matrix), and the solver test-suite and
Stack Overflow items (inequalities, radicals, Lambert W, and more).

## Zero-dimensional Gröbner fibres

In shape position, a complex coordinate over a projection of degree
higher than four can be returned as an exact polynomial in the indexed
projection root. The coordinates of a tuple refer to the same root;
there is no need to isolate a separate minimal polynomial for each one.
Coordinates with a restricted domain still go through algebraic
simplification before membership is checked.

Outside shape position, a bounded triangular search can extend an
irrational projection root through successive coordinates. At each level
it solves the equations involving only that coordinate after substitution,
accepting only an unconditional finite set (possibly empty). This covers
rational fibres and exact linear or quadratic fibres over algebraic
coefficients. For example, over the reals `x² = y ∧ y² = z ∧ z² = 2`
has two points above `z = √2`, both with `y = 2^(1/4)`. Any equations
involving earlier coordinates are carried into each child, not dropped.
An undecided or over-budget fibre retains the original equations and every
coordinate already fixed in that branch. This adds no method or evidence
level.

## Not built

- Disjunctions and general multivariate inequalities.
- General positive-dimensional varieties outside polynomial graphs and coupled
  systems with irrational fibres outside the supported triangular cases.
- Multivariate radical systems, symbolic radical projections, nonlinear congruences,
  and general nonlinear Diophantine equations.
- Cubic and quartic formulas (`form=`); `root(…)` covers them.
- General nonlinear separable flows, implicit ODE relations and boundary-value systems.

### Lambert W

[`lambert_w(z, branch=0)`](elementary-function-rules.md#lambert-w-approved-2026-12-19)
spells the principal branch, not the complete inverse relation. The `inverse` method
recognizes `c*x*exp(x) = a` for a nonzero rational `c` and a real unknown. It follows
the two monotone real pieces of `x*exp(x)`, so `-1/e < a/c < 0` has two preimages and
`a/c = -1/e` has one. The complex problem remains unsolved until complex branch
coverage is available.

### Positive-base exponential equations on the reals

The existing `inverse` method can solve a pair of terms with positive
bases and affine integer exponents. After absorbing constant shifts into
coefficients, write it as `A B^x = C D^x`. For equal effective bases the
solution is all reals exactly when `A = C`; otherwise it is empty. For
unequal effective bases there is one solution
`log(C/A)/log(B/D)` exactly when `A` is nonzero and `C/A` is
positive real. If both coefficients vanish, every real is a solution;
all other cases are empty. Bases outside the positive reals remain
unsolved; discarding them would discard possible isolated solutions.

For commensurate positive bases and rational coefficients, substitute
`t = b^x` and clear negative powers of the nonzero `t`. Exact real root
isolation and the filter `t > 0` give all possible `t`. For `b ≠ 1` this
map is a bijection from the reals onto the positive reals and each root
gives `log(t)/log(b)`. At `b = 1` test the polynomial at `t = 1` instead.
The power-relation and polynomial degree searches are bounded; an
unsupported case is left unsolved, not declared root-free.
