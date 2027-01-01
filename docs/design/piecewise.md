# Piecewise values

Approved 2026-12-17: piecewise values are the form of partial and parameter-dependent answers
([integration](integration.md)), they print with `otherwise=`
([printing and parsing](printing-and-parsing.md)), and guards stay on their branch
([construction and conditions](construction-and-conditions.md)). Everything else on this page
is **as built on the `piecewise` branch, 2026-12-17, pending approval**; names that need
approval are listed in [open questions](open-questions.md#piecewise-values-2026-12-17).

```python
x, n = Symbol("x"), Symbol("n")
Piecewise((x**(n + 1)/(n + 1), n.not_equal_to(-1)), otherwise=log(x))
```

## The value

A piecewise value is ordered branches, each a value and the condition that chooses it, and an
optional otherwise value. Its value at an input is the value of the **first** branch whose
condition holds there.

- Without an otherwise value it is **undefined where no condition holds**. Nothing is attached
  for that (no guard `c₁ ∨ c₂ ∨ …`): evaluating there, or substituting values that make every
  condition false, raises `Undefined`, exactly as a guard proved false does. A guard would
  repeat every condition and make substitution decide each one twice.
- A condition that is undefined where it is asked (`1/x > 0` at `x = 0`) makes the value
  undefined there; a condition is asked only where the earlier ones are false. Connectives
  read left to right: `c ∧ d` is false where `c` is, without asking `d`.
- It is an ordinary `Expression`: a call of the built-in `piecewise` (fixed identifier
  `BuiltinFunction::Piecewise`), arguments `value₁, condition₁, …`, the otherwise branch being
  a final condition `true`. So `Piecewise((a, c), otherwise=b)` and `Piecewise((a, c),
  (b, Condition.true))` are one value.
- The function keeps its arguments' guards in place (kernel property
  `keeps_argument_guards`, the one kernel addition besides the identifier), so a guard on a
  branch value stays on that branch: `Piecewise((x/x, y > 0), otherwise=2)` is
  `Piecewise((1  (x ≠ 0), y > 0), otherwise=2)`, defined at `x = 0` when `y ≤ 0`.

### Canonical form

Construction keeps values unique without changing meaning. Each step has a theorem in
`lean/Verin/Rules/Piecewise.lean`, cited when recording:

| Step | Theorem |
|---|---|
| A branch is dropped if its test is total and the facts prove it false | `piecewiseDropFalse` |
| A test proved true becomes the otherwise branch when its evaluation is defined; any explicit guards move to the branch's value | `piecewiseEndTrue`, `piecewiseEndGuardedTrue` |
| A branch repeating an earlier condition is dropped | `piecewiseDropRepeated` |
| Adjacent branches with the same value and total tests merge: `(v, c₁), (v, c₂)` is `(v, c₁ ∨ c₂)` | `piecewiseMergeAdjacent` |
| An inner piecewise value is spliced in as the otherwise branch, or when it has an otherwise branch and both the outer test and all inner tests are total | `piecewiseSpliceTotal`, `piecewiseSpliceLast` |
| The first condition's guards float out (it is always asked) | `piecewiseFloatFirstGuard` |
| Guards every branch value carries float out | `piecewiseFloatCommonGuard` |
| A lone otherwise branch is its value | `piecewiseOtherwiseOnly` |
| No branch left raises `Undefined` | (no input chooses a branch) |

`lean/Verin/MustFail/Piecewise.lean` refutes the tempting wrong rules: reordering branches,
merging equal values that are not adjacent, splicing a partial inner value into a middle
branch, dropping a branch whose condition is undefined, and floating a later condition's
guards or a guard only some values carry.

Conditions are decided **from facts only** (no deduction engine at construction): the
constants, connectives, relations between exact numbers or identical sides, the sign facts of
a relation's difference (`x + 1 > x`), and membership of exact numbers and of values whose
facts place them in a standard set. Anything else stays a condition.

### Facts

What every branch value has: the standard domains and sign facts common to all values, a
shape, declared domain, or registered slot only when all agree (`piecewiseFacts`). So a
piecewise value of real branches is real, of positive ones positive.

## Arithmetic and functions: kept, not distributed (proposed)

Construction never moves an operation into the branches: `Piecewise(...) + 1` stays a sum
with a piecewise term, and `sin(Piecewise(...))` a call. Why:

- construction of everything else pays nothing (no rule looks for piecewise arguments);
- products of piecewise values never multiply branches (`k` values of `n` branches would give
  `nᵏ`);
- every consumer already handles a piecewise value anywhere in an expression: substitution
  chooses its branch, evaluation and the checkers decide its conditions, derivatives go
  through it.

SymPy (`piecewise_fold`), Mathematica (`PiecewiseExpand`), and Maple make the same choice.
Moving operations into the branches is an explicit operation (**approved 2026-12-19**, implemented):
`e.distribute_piecewise()`, lifting every piecewise value to one at the top, with the
product of branches ordered lexicographically (correct for ordered branches: where a value
is defined, the first true pair is the pair of first true conditions), zipping instead when
two values have the same conditions, and a `maximum_branches=` cap counting emitted branches (the fallback included). Over the
cap the result is incomplete with reason "branch limit", keeping the exact undistributed
expression, as the time and memory limits do; no exception and no report object. Branches the
original would not reach are not evaluated; undefined regions stay undefined. C:
`verin_distribute_piecewise` with a branch-limit option. Held arguments and binder
bodies remain in their own scope. Partial tests on a path use an ordered Boolean
indicator so a test is never read before the tests that select it.

`0·Piecewise(...)` stays a product, like `0·u` for any `u` whose definedness construction
can't read (`guards::preserve` would need the branches' definedness; not yet).

## Substitution

`substitute` goes through a piecewise value branch by branch, so a branch whose condition
becomes false is never built (`Piecewise((1/x, x ≠ 0), otherwise=5)` at `x = 0` is `5`, and
`1/0` is not evaluated):

1. Conditions are replaced in order; one that becomes undefined ends the list (inputs reaching
   it are undefined).
2. Construction decides which branches remain, on stand-in values (the branch numbers).
3. Only the remaining branches' values are replaced. A value that becomes undefined is
   undefined wherever its branch is chosen: the branch is removed and later conditions get
   `¬c`.
4. The remaining branches are constructed again.

A Boolean test short-circuits during substitution too. If substitution into
an operand reaches a pole, only the paths that stopped earlier remain
valid. For example, after substituting `y = 0` into a test
`x > 0 ∧ 1/y > 0`, the test stays false at `x ≤ 0` and is undefined at
`x > 0`. An explicit replacement for an entire test takes precedence over
substituting into its operands; internal branch selectors are not input
subexpressions and therefore cannot match an exact replacement.

**Assumptions (2026-12-18):** `.assume` checks conditions in order, skips
proved-false branches before rebuilding their values and stops at a proved-true
branch. A potentially selected but undefined value stays on its branch rather
than falling through to a later value.

## Evaluation at points and enclosures

The checkers' evaluator decides the conditions in order with the existing condition
machinery (exact values, then boxes) and evaluates only the chosen branch. An undecided
condition gives no value: `Undecided` with boxes (more precision may decide), `Unknown`
exactly. It never guesses a branch. Recorded canonical-form steps and claims with piecewise
values check at sample points like any other.

## Derivatives

Branch by branch, conditions unchanged. Each branch is differentiated with its own
requirements and memo, so what a branch needs (its guards, what dropping its terms loses)
stays on that branch; only the first condition counts as stated or required by the whole.

The claim adds a boundary caveat, as the [derivative design](derivatives.md) states caveats
for cuts: where the chosen branch is the same on a neighborhood of the point (always, when no
condition mentions the variable, as in `n ≠ -1` for `∫ xⁿ dx`), the result is the
derivative. On the boundary of a condition that mentions the variable nothing is claimed:
`Piecewise((0, x = 0), otherwise=x)` is `x`, but the formula gives `0` at `0`.
[`derivativePiecewise`](../../lean/Verin/Rules/PiecewiseDerivatives.lean)
uses the ordered `choose` semantics: earlier conditions are defined and
false, the selected one is defined and true, and its value is defined
throughout a neighborhood. Skipped values can be undefined. The singleton
example is [proved as a counterexample](../../lean/Verin/MustFail/CutDerivatives.lean).
[`PiecewiseBoundary.lean`](../../lean/Verin/Rules/PiecewiseBoundary.lean) has the boundary,
which the rule doesn't use yet:
`derivativePiecewiseAgree` (all branches have the same value and derivative there),
`derivativeBranchAccumulates` (the branch gives the only possible derivative),
`derivativePiecewiseGlue` and `derivativePiecewiseSides` (equal one-sided derivatives and
values give a derivative), `derivativePiecewiseCorner` (different ones refute it), and
`derivativePiecewiseIsolated`.

`taylor_at_points` computes a piecewise value's jet from the branch chosen at the point,
and only where that choice is stable: a condition that mentions the variable must have sides
that differ at the point (continuous sides then differ nearby), and along a complex variable
an order that holds is a boundary (it holds on the real line only). Otherwise the point is
skipped.

## Printing and parsing

| Form | Example |
|---|---|
| One line | `Piecewise((1, x ≠ 0), ((x/y  (y ≠ 0)), x > 1), otherwise=0)` |
| Code | `Piecewise((1, x.not_equal_to(0)), ((x/y).assume(y.not_equal_to(0)), x.greater_than(1)), otherwise=0)` |
| LaTeX | `\begin{cases} 1 & \text{if } x \neq 0 \\ 0 & \text{otherwise} \end{cases}` |

The parser reads the one-line form (`Expression.parse(str(e)) == e`, including guarded branch
values: a list item may be followed by its guards after two spaces, as a whole value may) and
`piecewise(v, c, …, w, true)`, the registered function with flat arguments. Errors name the
fix: a branch that is not a pair, an otherwise value that is not last, no branch at all.

## Python and storage

`Piecewise(*branches, otherwise=None)` builds the value; a Python `bool` as a condition
raises the teaching error. Saving and loading need nothing new (a piecewise value is a call
with guarded arguments).

## Completeness

`e.is_complete()` (**name proposed**) is `True` when no part of `e`, in any branch, is an
operation's unevaluated result. Precisely: an unevaluated result is a call of a function
registered with the property `unevaluated_operation`, which an operation that finds no method
returns (`integrate`'s unevaluated integral, `solve`'s remaining equations, when they land).
The walk enters every branch, guard, and argument once and forces pending values (a pending
value is a computation not yet run, not an unevaluated result). With no such function
registered, every value is complete.

## Speed

Construction of non-piecewise values runs the same code as before plus one branch on a
property already loaded (`keeps_argument_guards`, in the kernel's argument gathering);
printing tests for piecewise only in the fallback arm of the call printer.

Paired A/B against the branch point (`just bench --compare 250d7ac`, retired instructions,
2026-12-17): geometric mean 0.989, nothing slower beyond noise. Two code-placement effects
were found and fixed on the way. A helper added to `printing/src/structure.rs` changed what
the compiler inlined (+14% printing polynomials and matrices), so it lives in its own module.
The piecewise facts rule became a second caller of `Ctx::facts` in core-functions, so it
stopped being inlined into the sum and product facts loop (+2.3% on a 5000-term sum).
`Ctx::facts` is now always inlined: that workload takes 13% fewer instructions than before,
and the small arithmetic workloads 3–9% fewer.
