# Expressions and types

Every mathematical object is an `Expression`. Approved 2026-12-16 unless noted.

```
Expression
├── Number
│   ├── Integer, Rational
│   ├── Float                  correctly rounded (see numbers)
│   ├── Approximation          guaranteed digits with an enclosure
│   └── NamedConstant          pi, E, I
├── Symbol                     a value in its domain (default Complexes)
├── InfiniteValue              infinity, -infinity, complex_infinity (not Numbers)
├── Function                   sin, user-defined f
│   └── Operator               maps functions to functions
├── FunctionCall               sin(x), f(x, y)
├── Condition                  relations, logic, quantifiers, Condition.true/false
├── SetExpression              any set: Reals, Interval, FiniteSet, ...
├── SequenceExpression         integer-indexed sequences
├── Matrix
├── Rule                       a pure rewrite rule
├── Ring, Field, PolynomialRing
├── Indeterminate              created only by PolynomialRing
├── LazyExpression             a pending value (see evaluation and laziness)
└── Shape                      geometry (designed, pending with its toolkit)
```

**As built in Python (2026-12-17):** native classes `Expression`, `Number` (`Integer`,
`Rational`), `Symbol`, `InfiniteValue`, `Function`, `FunctionCall`, `Condition`, `SetExpression`; each result
is wrapped by its node (sums, products, and powers stay `Expression`; a guarded value takes
its value's class). Generated condition methods attach to `Condition` only. Classifying a
result costs one node read (about 100 instructions on `x + y`).

## Symbols

- `Symbol("x")` has `domain=Complexes` by default: a finite complex number, as
  in Lean. So `0*x` is `0` and `x - x` is `0`, with nothing dropped. Infinite
  values come only from `infinity` or symbols whose domain allows them.
- One name means one symbol in a workspace (`NameConflict` otherwise).

## Functions and operators

- `Function` (`sin`, `f`) and `FunctionCall` (`sin(x)`); `e.function`,
  `e.arguments`.
- **Named** functions and operators have identity by name, which is required
  for unknown functions. **Anonymous** ones have identity by formula. Display
  may derive names (`f′`, `H²`) without registering them.
- **As built (2026-12-17; names proposed):** `Function("q1", decorations=,
  arity=, codomain=)` declares an undefined function in the workspace; it is
  the symbol `q1` with domain `Functions(codomain, arity)`, so it shares the
  symbol table with symbols (`NameConflict` on a clash). Python wraps it as
  `Function`; calling any `Function` (`q1(t)`, `sin(x)`) builds a call, a
  `FunctionCall`, whose `.function` and `.arguments` give its parts.
  Derivatives are calls of the head `derivative_of(q1, 1)` (also a
  `Function`), printed `q1′(t)`. See [derivatives](derivatives.md).
- `Operator` (approved 2026-12-12, placed under `Function` 2026-12-16):
  `Operator.from_formula([name,] f)`, applied by calling, `A * B` composes,
  `is_linear` computed from the formula, spectral methods only for operators
  proved linear.

  **As built:** `Operator` is a `Function` backed by a distinct engine value.
  `Operator.from_formula(lambda f: f)` captures a symbolic formula once;
  `Operator.from_formula("D", lambda f: derivative_of(f, 1))` uses the
  existing partial-derivative head. A unary Verin lambda can also supply the
  formula. Named operators have one formula per workspace; an incompatible
  redeclaration raises `NameConflict`. Anonymous operators compare by their
  canonical formula, including the ordered, flattened sequence of a
  composition. `A * B` applies `B` first. A formula must return a function
  when applied. `is_linear` returns `True` or `False` when the formula decides
  it (e.g. identity or a nonzero constant function), and `None` otherwise.
  There is no new proof-evidence level or spectral API. The constructor,
  application and linearity check have shared Rust and C declarations.

## Constants and infinities

- `NamedConstant` is a `Number`, a sibling of `Symbol`.
- `InfiniteValue` covers `infinity` and `-infinity` (in the extended reals, as
  Lean's `EReal`) and `complex_infinity`. `infinity - infinity` and
  `0 * infinity` raise `Undefined`.

## Conditions

`Condition` is the class of all conditions: equality, inequality, orderings,
set membership, `&`, `|`, `~`, implies, the quantifiers "for all" and "there
exists" (needed for `rule.as_equation()`), and the constants `Condition.true`
and `Condition.false` (printed lowercase). Equations are written
`lhs.equal_to(rhs)`; `==` stays Python's structural comparison. See
[construction and conditions](construction-and-conditions.md).

**Status (2026-12-18):** `Condition.always()` and `Condition.sometimes()`
return Python booleans or `Unknown`, as does `Expression.allows(condition)`.
Neither a condition nor `Unknown` converts implicitly to a boolean.

## Rings and polynomials

- There is no `Polynomial` type. Ordinary polynomial algebra on expressions
  uses Expression methods, such as `degree(variables=x)`; ambiguous variables
  raise.
- Indeterminates come only from rings:
  `R, x = PolynomialRing("x", coefficient_domain=Rationals)`, `x.ring` is `R`.
- `Rationals`, `Integers`, `Reals`, and `Complexes` are both sets and their
  rings or fields, as in Lean. There are no `QQ` or `ZZ`. Finite fields are
  `FiniteField(q)`.
- **Into a ring:** `R(expr, variables={symbol: indeterminate})`. `variables=`
  may be omitted when names match exactly; a partial mapping is completed by
  exact name; two symbols mapping to one indeterminate raise; an unmatched
  symbol is a coefficient if the coefficient domain contains it and otherwise
  raises. With one indeterminate, `variables=s` works.
- **Out of a ring:** evaluation, `p(values)`.
- A ring's indeterminates are scoped to the ring, so they never conflict with
  same-named symbols.
- **Mixing:** values the ring contains are absorbed; anything else raises and
  names the fix. There is no automatic move to a bigger ring.

**Status (2026-12-18).** `crates/algebra/src/scoped.rs` implements the
one-name constructor above. The ring owns the variable, including when a
workspace already contains a symbol of that name. Its expressions retain
the ring even after cancellation to a constant. For example:

```python
from verin import Integer, PolynomialRing, Rationals, Symbol

R, x = PolynomialRing("x", coefficient_domain=Rationals)
s = Symbol("s")
p = R((s + 1)**2, variables={s: x})
assert x.ring is R and p == (x + 1)**2
assert p(2) == Integer(9)
```

`Ring` and `Field` are also roles of the standard sets. Mixed operations
check the coefficient domain; conversion rejects nonpolynomial dependence
and guards on the variable, including a denominator cancelled before the
call. `FiniteField(q)` checks machine-word prime powers; integer and
invertible-denominator rational coefficients use the prime subfield. This
does not yet specify coordinates for arbitrary extension-field elements or
a calling convention for several generators. The existing expression
algorithms over rational and Gaussian coefficients are not promoted to
algorithms over arbitrary fields by this constructor.

## Matrices

- `Matrix` is immutable. Matrix symbols are `Symbol("A", domain=Reals**(m, n))`.
- **Entry domains are facts by default,** inferred and recomputed, never
  obstacles: an integer matrix plus `sqrt(2)` times the identity is a real
  matrix.
- **`entry_domain=` computes in that ring,** with the strict mixing rules
  above. Over `Integers`, only matrices with determinant ±1 are invertible.
- `*` is the matrix product. There is no `@`.
- `inverse`, `determinant`, the matrix exponential, and matrix powers are
  deferred (see [evaluation and laziness](evaluation-and-laziness.md)).

### Deferred operations

**Status (2026-12-18).** `Symbol("A", domain=Reals**(m, n))` accepts
nonnegative integer dimensions, including symbols declared in `Naturals`.
Shape facts distinguish a matrix from a scalar. `A.shape()` reads those
facts; `A * B` checks the inner dimensions and preserves operand order.
Entries, sums, products, transpose, trace, determinant, inverse, square
solves, exponential and powers may remain symbolic. Inverting twice retains
the nonzero determinant guard. No new result is treated as a proof.

`A.inverse()`, `A.determinant()`, `exp(A)` and `A**n` defer computation
and check squareness immediately. See [implemented shortcuts](evaluation-and-laziness.md#implemented-shortcuts).
Inferred entry domains are not a request for strict ring arithmetic; the
placement of `entry_domain=` on public signatures is still open.

## Units

Units follow the approved design from 2026-12-11 (dimensions, dimension
systems, quantity kinds, units, unit systems). Quantities are ordinary
Expressions; dimension is a build-time fact; `Symbol("m", quantity=...)`;
`.convert_units` and `.convert_unit_system`. The core is part of the first
stage (see [scope](scope.md)).
