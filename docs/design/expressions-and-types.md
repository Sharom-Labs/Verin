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
│   ├── Interval               (approved 2026-12-19)
│   ├── FiniteSet              (approved 2026-12-19)
│   └── ImageSet               (approved 2026-12-19)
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
- **Application** puts the arguments in wherever a parameter occurs, also in
  nested lambdas and operator formulas, so `(x ↦ (y ↦ x - y))(5)(3)` is `2`.
  Every application uses the kernel's one instantiation
  (`crates/kernel/src/ctx/instantiate.rs`). A nested lambda never captures an
  argument. An argument that mentions a symbol the function binds where the
  argument would go raises `InvalidArgument`: rename the bound symbol first.
  An application may set off others inside it, as a recursive function does,
  at most 2,700 levels deep (one for each expression entered on the way, two
  for each application), and raises beyond that, since
  `(f ↦ f(f))(f ↦ f(f))` never ends. The limit fits the 2 MB stack of a
  worker thread by measurement; a build without optimization, whose frames
  are larger, stops at 400.
- **Symbols bound by name.** Lambdas, and sums, products, and definite
  integrals over them, bind slots. These calls bind a symbol by its name,
  and their registration says so (`FunctionProperties::binds_symbols`):

  | Call | Binds | In | Outside the scope |
  |---|---|---|---|
  | `for_all(x, …, body)`, `exists` | `x, …` | `body` | |
  | `ImageSet(element, n, …, where)` | `n, …` | `element`, `where` | |
  | `limit(e, x, to[, side])`, `no_limit(e, x, to[, side], evidence)` | `x` | `e` | `to`, `side`, `evidence` |
  | `solve(equations, unknowns)`, `solution(equations, unknowns, cases)` | the symbols in `unknowns` | `equations`, `cases` | |
  | `integral(f, x)`, not computed | `x` | `f` | |

  A bound symbol is not a free symbol of the call, and application,
  substitution, and rules neither replace nor capture it. The one exception
  is `integral(f, x)`, a function of the same `x`: there `x` is free, can be
  replaced by another symbol that `f` does not mention, and raises for
  anything else, since an integral that is not computed has no value at a
  point. The invocation kept by a stopped call (`time_limit(…)`) is not
  covered yet.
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

- `NamedConstant` is a `Number`, a sibling of `Symbol`. Python wraps `pi`,
  `E`, and `I` as `NamedConstant` regardless of how they were built, including
  the canonical `(-1)^(1/2)` spelling of `I`.
- `InfiniteValue` covers `infinity` and `-infinity` (in the extended reals, as
  Lean's `EReal`) and `complex_infinity`. `infinity - infinity` and
  `0 * infinity` raise `Undefined`.

## Conditions

`Condition` is the class of all conditions: equality, inequality, orderings,
set membership, `&`, `|`, `~`, implies, the quantifiers "for all" and "there
exists" (needed for `rule.as_equation()`), and the constants `Condition.true`
and `Condition.false` (printed lowercase). Equations are written
`lhs.equal_to(rhs)`. Between expressions, `==` is structural; when one
operand is a plain Python number, see [comparing with Python numbers](numbers.md#comparing-with-python-numbers).
See also [construction and conditions](construction-and-conditions.md).

**Status (2026-12-18):** `Condition.always()` and `Condition.sometimes()`
return Python booleans or `Unknown`, as does `Expression.allows(condition)`.
Neither a condition nor `Unknown` converts implicitly to a boolean.

**Sets (approved 2026-12-19).** Names follow one rule: types are capitalized,
operations are lowercase. `Interval` and `FiniteSet` are subclasses of
`SetExpression`, so `isinstance(s, Interval)` works. Set algebra is dot methods,
with the names Python's own sets use: `A.union(B)`, `A.intersection(B)`,
`A.difference(B)`. An unevaluated result prints with a lowercase head,
`union(A, B)`, like `sin(x)`; Python has no builtin of that name. No operators
(`|`, `&`, `-`) on sets for now: `|` and `&` already mean "or" and "and" on
conditions. `ImageSet(element, t, where=condition)` is in [solving](solving.md).

Finite sets can be read as `Expression.parse("FiniteSet(1, 2)")`. Membership
proves inclusion when any member equals the candidate, and exclusion only
when every member is proved different. Undecided equalities stay unknown.

## Rings and polynomials

- There is no `Polynomial` type. Ordinary polynomial algebra on expressions
  uses Expression methods, such as `degree(variables=x)`; ambiguous variables
  raise.
- Indeterminates come only from rings:
  `R, x = PolynomialRing("x", coefficient_domain=Rationals)`, `x.ring` is `R`.
- **Extension fields (approved 2026-12-19):** `F, a = FiniteField(9, generator="a")`
  returns the field and its generator, like `PolynomialRing`. Elements are written
  `2 + a`. The defining polynomial defaults to the Conway polynomial (the published
  standard GAP, Magma, and Sage use), so saved elements keep their meaning; sizes
  outside the tables require `modulus=`, given as a polynomial (`x**2 + 1` with `x`
  from a ring over the prime field), never a coefficient tuple. Irreducibility and
  degree are checked; fields with different moduli are never identified. A generator
  need not generate the multiplicative group.
- `Rationals`, `Integers`, `Reals`, and `Complexes` are both sets and their
  rings or fields, as in Lean. There are no `QQ` or `ZZ`. Finite fields are
  `FiniteField(q)`.
- **Into a ring:** `R(expr, variables={symbol: indeterminate})`. `variables=`
  may be omitted when names match exactly; a partial mapping is completed by
  exact name; two symbols mapping to one indeterminate raise; an unmatched
  symbol is a coefficient if the coefficient domain contains it and otherwise
  raises. With one indeterminate, `variables=s` works.
- **Several generators (approved 2026-12-18):** use
  `R, x, y = PolynomialRing("x", "y", coefficient_domain=Rationals)` or
  `PolynomialRing(("x", "y"), coefficient_domain=Rationals)`. The written
  order is the variable order; spaces do not separate names inside a string.
- **Out of a ring:** evaluate with `p({x: 2, y: 5})`. A partial mapping
  returns a polynomial in the remaining variables in the same ring:
  `p({x: 2})({y: 5})` equals full evaluation. Keys must be the ring's own
  indeterminates. Several-variable rings never take positional points;
  one-variable rings also allow `p(2)`.
- A ring's indeterminates are scoped to the ring, so they never conflict with
  same-named symbols.
- **Mixing:** values the ring contains are absorbed; anything else raises and
  names the fix. There is no automatic move to a bigger ring.

**Status (2026-12-18).** `crates/algebra/src/scoped.rs` implements both constructors above. The ring owns its generators, including when a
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
call. This applies to explicit source mappings and to guards already written
with the ring's own generators. A keyed evaluation likewise requires resolving
any guard on the generator being replaced. Guards on independent parameters
are retained. `FiniteField(q)` checks machine-word prime powers; integer and
invertible-denominator rational coefficients use the prime subfield. This
does not yet specify coordinates for arbitrary extension-field elements. The existing expression
algorithms over rational and Gaussian coefficients are not promoted to
algorithms over arbitrary fields by this constructor.

## Matrices

- `Matrix` is immutable. Matrix symbols are `Symbol("A", domain=Reals**(m, n))`.
- **Entry domains are facts by default,** inferred and recomputed, never
  obstacles: an integer matrix plus `sqrt(2)` times the identity is a real
  matrix.
- **`entry_domain=` on the matrix value (provisional 2026-12-18, to be
  subject to review):** `Matrix(rows, entry_domain=R)` computes in `R`
  and matrix results retain `R`. Inferred and strict matrices do not mix
  implicitly, nor do matrices in different explicit rings. Move a matrix
  into the common ring with `Matrix(M, entry_domain=R)`, not an option on
  individual operations. Over `Integers`, only matrices with determinant
  ±1 are invertible.
- `*` is the matrix product. There is no `@`.
  **Matrix exponential actions (approved 2026-12-19):** `exp(A) * v` stays exact;
  when no exact computation terminates it stays symbolic. Approximation happens
  only when asked, with `.numeric(digits=...)`, which computes the action directly
  (without forming `exp(A)`) as a certified enclosure, or an honest incomplete one.
- `inverse`, `determinant`, the matrix exponential, and matrix powers are
  deferred (see [evaluation and laziness](evaluation-and-laziness.md)).
- `A.norm()` defaults to the Frobenius norm. `A.norm(p=2)` is the spectral
  norm: it supports rational matrices and finite scalar entries on a
  diagonal, in a single row, or in a single column. For a single row or
  column the two norms agree, including for complex and symbolic entries.

### Deferred operations

**Status (2026-12-18).** `Symbol("A", domain=Reals**(m, n))` accepts
nonnegative integer dimensions, including symbols declared in `Naturals`.
Shape facts distinguish a matrix from a scalar. `A.shape()` reads those
facts; `A * B` checks the inner dimensions and preserves operand order.
Entries, sums, products, transpose, trace, determinant, inverse, square
solves, exponential and powers may remain symbolic. Inverting twice retains
the nonzero determinant guard. No new result is treated as a proof.

`A.inverse()`, `A.det()`, `exp(A)` and `A**n` defer computation
and check squareness immediately. See [implemented shortcuts](evaluation-and-laziness.md#implemented-shortcuts).
Inferred entry domains are not a request for strict ring arithmetic. The
explicit constructor is implemented through the shared Rust, Python, and C
API. Exact strict operations decline when their result cannot be represented
in the chosen ring; they do not silently promote to a larger field. A formal
characteristic polynomial keeps a declared standard domain or finite field as
its coefficient domain. Over a polynomial entry ring, its fresh formal
variable follows the original generators in the result ring's variable order.
Characteristic-polynomial certificates give exact replay on unguarded literal
integer and rational matrices of order one through eight with those declared
entry domains. Replay checks the result's domain, variable, and coefficients
against independent determinants; it does not treat a finite field as a
subring of the rationals.
A deferred rectangular `echelon_form()` exposes its shape without reducing
entries, and the result retains its declared ring. Tiny integer and finite
field inverses and negative powers reject a known nonunit determinant
before deferring; the check uses the declared ring, not the representatives
as rational numbers.

## Units

Units follow the approved design from 2026-12-11 (dimensions, dimension
systems, quantity kinds, units, unit systems). Quantities are ordinary
Expressions; dimension is a build-time fact; `Symbol("m", quantity=...)`;
`.convert_units` and `.convert_unit_system`. The core is part of the first
stage (see [scope](scope.md)).
