# Expression depth and the engine stack

Depth measures the **longest dependency path**, not the number of nodes,
terms or occurrences. A leaf has height zero. At publication the store reads
only the immediate children's heights and checks one plus their maximum.
That includes symbol domains, operands of deferred calls, the quiet call path
and nodes reconstructed from disk. Rejection leaves the children usable.
The same check covers intermediate and final results even when they are
deeper than the arguments. Handles do not own their children; dropping the
arena does not recursively drop a tree.

Native expressions allow 20,480 edges. That admits 10,000 alternating
arithmetic and function layers, with room for a wrapper or a condition.
The height is a `u16`, not part of identity, hashing or the saved format.

## Before there is a node

The parser counts active descents, not tokens. It admits 20,480 nested
levels plus the final primary. A right operand of a power or implication,
a prefix and a return from a group to the expression grammar all count.
The lexer can reject excessive delimiter and implication nesting before
allocating the whole token stream. A flat sum or a sequence of sibling
arguments does not consume the same budget. A shallow text can still make
a deeper result; the store checks that independently.

Saved expressions use a table of handles. Owned containers and encoded
value lists are different: they can escape the call and be cloned or
dropped on a host stack. Their separate limit remains 64. WebAssembly
has a fixed stack; it retains the smaller budgets of 72 expression edges
and 32 syntax levels.

## Choosing the boundary

The Rust API supplies a context inside `Workspace::run`. This covers
operations that bypass registry dispatch, such as comparison, as well as
the bindings. Parallel helpers enter at the start of the worker, before
claiming chunks. Moving a call to a new thread instead would require a
`Send` bound on callers and results and change thread identity, thread-local
state and callback behavior. A larger default worker stack alone would not
protect a caller's main thread. Instrumenting individual recursive functions
would leave uninstrumented visitors and cross-crate recursion exposed.
Rewriting every visitor as a work list is unnecessary for bounded paths.

## Nested application

Expression height bounds traversal of a *given* body, not evaluation of
an untyped function that applies itself. In particular a cycle of beta
reductions need not publish any deeper node. Keep the application walk's
logical counter (one per body edge and two per new application) and its
cancellation checks. Charge the whole chain against the same engine stack,
not a new stack per application. Replace the default-worker-derived 400
and 2,700 thresholds with a common allowance from the expression budget.
Allow for an outer body walk and a final nested walk in addition to that
allowance. The measured application costs of 4.4 KB per level in debug and
0.7 KB in release must be included when sizing this combined path. Keep a
logical stop even if the platform has spare stack: self-application must
not run forever.
