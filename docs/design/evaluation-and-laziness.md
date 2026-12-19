# Evaluation and laziness

Approved 2026-12-16.

## The contract

Every operation returns its value. The engine may postpone work it can prove
you never need. A deferred value can't be told apart from an eager one by
anything observed about the result: it prints, compares, hashes, and saves the
same. A property test checks this for every deferred operation.

## Incomplete results

Approved 2026-12-18. If an operation reaches a time or memory limit, it
returns an incomplete value: the unevaluated operation, an undecided truth
value, a wider enclosure, or the best form it could justify. Invalid input
and cancellation remain errors. Not finding a method is distinct from
running out of resources.

- `r.is_complete()` is false exactly when `r.incomplete_parts()` is nonempty.
- Each record exposes `.part`, `.reason` (`"time_limit"`, `"memory_limit"`,
  or `"no_method"`), and `.hint` with what to try next. `r.describe()` lists
  them together with the current value.
- Printing shows the reason first: `incomplete("time limit", factor(x⁴⁰ - 1))`.
  The other resource labels are exactly `"memory limit"` and `"interrupted"`.
  A misspelling raises with a suggestion. Python `repr` quotes the marker
  inside `Expression.parse(...)`: reconstructing it does not run the call.
- Only unfinished work goes in the marker. For example, an integral sum
  can print `x⁴/4 + x + incomplete("time limit", integral(exp(x²), x))`;
  a factorization can put an exact divisor outside a marker for the quotient.

### Derivation steps and attempts (approved 2026-12-18, provisional)

A derivation and a search record are separate things. A `Step` is a true
statement justified by a rule under conditions; it can be checked on its own
and nests into substeps. Lazy iteration, `describe()`, recordings, and
certificates share it (C `verin_step`). An `Attempt` records what an algorithm
tried, including methods that failed and candidates it rejected, with the
outcome and the reason; negative results are information, not debug output.
An incomplete part whose reason is `"no_method"` exposes `.attempts`, so the
reason an answer is incomplete is one attribute away:

```python
part = r.incomplete_parts()[0]
for attempt in part.attempts:
    print(attempt.method, attempt.outcome, attempt.reason)
```

C spells the record `verin_attempt`. The attributes of `Step` and `Attempt`
beyond these are still proposals; the type names may be revisited.
  A stopped simplification shows `incomplete("time limit", simplify(best))`,
  where `best` is the best justified form rather than a speculative rewrite.
- Hints appear in `incomplete_parts()` and `describe()`, not in printed or
  notebook forms. Notebook display still identifies the incomplete parts.
- With a larger scope limit, explicit `.evaluate()` continues marked
  factorization and integration without recomputing their completed siblings.
  An unmarked `integral` is not retried. Simplification keeps the best form
  for ordinary mathematics and display. `repr` also preserves non-default
  invocation options, including ordered custom rule sets, weights and evidence
  requirements. Explicit evaluation uses those options with the new limits;
  it does not carry over the exhausted per-call budget. Opaque host callbacks
  cannot be reconstructed: a marker that needs one stays unfinished, and
  the original call must be supplied again. The original invocation can
  still reuse a disk-cache checkpoint where available.

Shared time and memory dispatch returns an inspectable unevaluated call
when an operation cannot publish an answer. Rust expression and Truth
results retain these diagnostics on success. Other typed results carry an
incomplete outcome through their existing error-information path; Python
returns the diagnostic expression even for calls that usually return a
scalar or collection.

Explicit retry uses the shared declarations for stopped mathematical calls,
not a hard-coded list of algorithm names. The ordinary readable marker keeps
its inputs; reconstruction also retains type information when the declaration
cannot recover it from the printed operands alone. Python evaluation of a
whole marker can return the operation's scalar, truth, or collection result.
A marker inside an expression can only be replaced by an expression. Session
I/O is resumed by the original session's explicit `resume`, not by a parsed
marker; opaque inputs still require the original invocation.

**Checkpoints within an algorithm.** A bounded factorization can retain its
square-free layers and their multiplicities, exact divisors verified during
multivariate lifting, and factors already found on either side of a rational
function. It marks each unfinished factorization separately. A bounded
Hermite integration over rational coefficients can retain its rational
antiderivative and mark only the remaining square-free integrand for the
logarithmic stage. The original method and input guards still apply. A
checkpoint is published only when the finished and remaining parts together
account for the input exactly. Hard memory stops do not do extra work to
assemble a partial sum or product.

Dimensioned partial integrals still need a diagnostic that can carry the
result's dimension. Parameter-dependent Hermite cases still finish as a unit
so a partial generic answer cannot lose its exceptional cases.

## Eager by default, `.lazy()` on request

- Operations are eager: `e.simplify()` returns an Expression.
- `e.op.lazy(...)` returns a `LazyExpression`, a pending value that is also a
  computation:
  - structural questions are answered without running it;
  - anything that observes it forces it;
  - iterating it runs it step by step, yielding `Step`s;
  - `.describe()` runs it to completion and returns all its steps;
  - `.evaluate()` forces it now and returns the result.
- Eager calls equal `.lazy().evaluate()` by construction.
- Unbounded computations, such as a series with no order, raise on
  `.evaluate()` or `.describe()` unless given a stop.
- A lazy value captures the settings in effect when it was created and keeps
  them for its whole life.

Example: `e.integrate.lazy(x).derivative(x)` gives `e` (with its conditions)
without integrating.

## Default-deferred operations

These return pending values by default, because beginners commonly compute a
large object only to use a small part of it:

| Operation | Structural shortcuts |
|---|---|
| matrix `inverse` | `inverse(A) * b` becomes a linear solve; `determinant(inverse(A))` is `1/determinant(A)`; `inverse(inverse(A))` is `A` |
| `determinant` | singularity by modular arithmetic or a kernel vector; sign and comparisons by certified enclosures; structure (triangular, definite) |
| matrix exponential | `exp(A) * v` by propagation; `determinant(exp(A))` is `exp(trace(A))`; `inverse(exp(A))` is `exp(-A)` |
| matrix powers | `(A**n) * v` by repeated matrix-vector products; single entries by fast exponentiation |
| `expand` | `coefficient_of`, `degree`, `substitute`, and `.equal_to(0).always()` on the compact form |
| definite integrals and sums | `.numeric()` uses certified numerical integration or summation, never the symbolic result |

Deferral always applies to these operations, whatever the size of the input.
Adding an operation requires the same justification. `simplify` stays eager;
the docs point to `.equal_to(...).always()` for equality tests.

## What forces a pending value

- **Never forces:** facts (`.domain`, `.shape`, guards), structural rewrites,
  and conditions decided by fast methods.
- **Forces:** `==`, hashing, printing, indexing, `.numeric()` (where no
  shortcut exists), saving, use as a cache key, and any operation without a
  structural shortcut.

Cheap checks (shapes, squareness, guards already provably false) still happen
at creation. Errors raised when a value is forced name where it was created.

## Markers

Deferred operations are marked in three places: their return type is
`LazyExpression[T]` (still an instance of `T` at runtime), their docs carry a
"deferred" badge and a first docstring line, and `value.is_deferred` reports
whether a value is still pending. The `Matrix` page has a "Deferred
operations" section.


## Implemented shortcuts

**Status (2026-12-18).** Typed Rust and C and generated Python now defer
matrix inverse, determinant, exponential, powers and `expand`. Cofactor
matrix and adjugate retain their declared deferral. Scalar `exp` is eager.
Python marks the calls in docstrings and annotations and exposes
`is_deferred` and `evaluate()`. The flag reflects the shared kernel memo. Rust and C callers observe
handles with `ctx.force` and `verin_evaluate` before comparing them; raw
handle equality is not a mathematical equality test.

- The inverse identities and solve shortcut preserve invertibility rather
  than accidentally returning a solution family for a singular matrix.
- Integer determinant comparisons use exact row norm bounds, a zero row,
  strict diagonal dominance or exclusion modulo a prime. A zero modular
  image does not prove singularity. Triangular integer and rational determinants
  compare exactly from their diagonals without forcing. For bounded small
  ordinary rational matrices, identical rows exhibit a left-kernel vector,
  and exact symmetric elimination can prove positive or negative definiteness
  and hence the determinant sign. Strict entry rings keep their own arithmetic.
  Undecided cases can force the determinant.
- Exponential actions use exact terminating propagation, including scalar
  shifts. On small rational matrices and supplied columns $B$, the engine
  can also check $A^2 B=qB$ exactly and apply the even and odd scalar series
  to $B$ and $AB$ (trigonometric for negative $q$, hyperbolic for positive
  $q$). The relation need not hold on other columns. A nonzero remainder is
  not rounded away: unsupported cases stay symbolic. Determinant and inverse
  can use the trace and negation identities.
- Small positive powers act by repeated products. A single numeric entry
  can use binary powers applied to one basis vector. Other cases use the
  existing matrix-power implementation.
- Compact polynomial questions use truncated convolution, degree rules,
  symbol substitution and bounded formal zero testing. Failure to find a
  counterexample does not establish a polynomial identity.

A derivative with respect to the same variable of a deferred automatic or
power-rule antiderivative can return a bounded exact polynomial integrand
without running integration. The original guards are kept. Other integrands,
explicit budgets, and certificate recordings use the ordinary evaluation
path. Deferred sums have an independent certified numerical path for finite
terms and proved geometric tails; see [discrete sums](sum.md).
`integrate` currently returns an antiderivative.

Python iteration and lazy `describe()` use the paused recording service
also used by C `verin_step`. They do not run the operation at iterator
creation, and each advance waits for the next recorded step or the result.
`describe()` returns the steps as a tuple; eager `describe()` still returns
the text diagnostic. Tracing a memoized pending result observes its root
invocation again (a memoized value alone is not a trace). Releasing a paused
iterator cancels it and releases the workspace; restart while it is paused
raises. A trace preserves captured result settings and grants no new evidence.
## As built: Python parity

Generated methods and functions expose `.lazy(...)` wherever the operation
has a lazy form. `simplify()` remains eager (including its existing `.report`
variant); `simplify.lazy()` does no simplification until observation.
`LazyExpression[T].evaluate()` gives `T`; a pending matrix is also a `Matrix`
at runtime. `is_deferred` distinguishes work still pending from a memoized
result, even when both references point to the same computation.

### Matrix deferred operations

`inverse()`, `determinant()`, `matrix_power(n)` (also `A ** n`),
`cofactor_matrix()`, and `adjugate()` defer by default. Shape and cheap checks
are available without running those operations. For example:

```python
from verin import Matrix

A = Matrix([[2, 1], [0, 3]])
B = A ** 5
assert B.is_deferred
B.shape()      # does not form the power
B[0, 1]        # observes the value
```

For structural queries, see [implemented shortcuts](#implemented-shortcuts).
Pending calls capture result settings; the current run supplies the execution
budget and cancellation, as for Rust and C.
