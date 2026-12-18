# Errors

A proved nonexistence result from a limit, sum, or product is a
[`NoLimit` expression](limits.md#outcomes), not an exception. An undecided
limit is an unevaluated value. Invalid inputs still raise.

Approved 2026-12-16.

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
├── LimitReached                    a resource ran out; the computation can resume
│   ├── TimeLimitReached
│   ├── MemoryLimitReached
│   └── Cancelled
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
- `LimitReached` errors carry `.resume`: the lazy computation with its saved
  steps.
- Every error says what to do next: the closest valid spelling, the failed
  condition, the limit and what was measured, or the install command.
- Leaf names have no "Error" suffix, deliberately; branch names keep it.
