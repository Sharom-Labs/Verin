# Errors

A proved nonexistence result from a limit, sum, or product is a
[`NoLimit` expression](limits.md#outcomes), not an exception. An undecided
limit is an unevaluated value. Invalid inputs still raise.

Approved 2026-12-16; amended 2026-12-18. Time and memory limits return
[incomplete values](evaluation-and-laziness.md#incomplete-results).
`LimitReached`, `TimeLimitReached`, and `MemoryLimitReached` are not part of
the approved public exception tree. The implementation still uses them on
legacy paths until the shared budgeted-call migration. Ctrl-C raises
`Cancelled`, also a `KeyboardInterrupt`.

```
VerinError                          root (renamed with the project)
├── MathematicalError               the answer provably doesn't exist
│   ├── Undefined                   x/0 exact, infinity - infinity, a guard proved false,
│   │                               a value outside a function's domain
│   ├── SingularMatrix
│   └── NotDiagonalizable
├── NotFound                        the engine couldn't find it; it may exist
│   ├── SolutionNotFound
│   ├── IntegralNotFound
│   └── RewriteNotFound
├── Cancelled                       the user cancelled the computation
├── EvidenceError                   the answer can't be vouched for as asked
│   ├── PrecisionNotReached
│   └── InsufficientEvidence
├── UsageError                      a mistake in how something was called
│   ├── NameConflict
│   ├── WorkspaceMismatch
│   ├── ShapeMismatch
│   └── NotPolynomial
└── InternalError                   a bug in Verin
    └── ClaimRefuted                a checker proved our own answer wrong
```

- Each error also inherits the matching Python built-in, so
  `except ValueError:` keeps working.
- "Provably doesn't exist" and "couldn't find it" are always separate.
- Every error says what to do next: the closest valid spelling, the failed
  condition, the limit and what was measured, or the install command.
- Leaf names have no "Error" suffix, deliberately; branch names keep it.
