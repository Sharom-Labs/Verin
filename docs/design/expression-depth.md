# Expression depth and the engine stack

Height is the longest dependency path, in edges. A leaf has height zero.
`Store::record` checks one plus the maximum height of the immediate children
before publication, including the quiet construction path. Symbol domains
and operands of deferred calls count too. The check applies to intermediate
results, answers deeper than their inputs, and nodes restored from disk.
A rejected parent leaves its children usable. Children are handles, so
releasing the arena does not recursively drop the expression tree.

The native limit is 20,480 edges. Thus `x + sin(e)` and `x * sin(e)` can
be iterated 10,000 times with space for a surrounding call or condition.
The height is a `u16`, not part of identity, hashing or the file format.
Repeated siblings do not add to it. Repeated conjunction and disjunction
flatten like addition rather than accumulating binary parents.

## Before publication

The parser counts active descents, not tokens. It admits 20,480 nested
levels plus the final primary. Right operands of powers and implications,
prefixes and groups count. The lexer can reject excessive delimiter and
implication nesting before allocating the whole token stream. Its per-group
implication counters are `u16`; a comma starts a sibling argument. A flat
sum does not consume the nesting budget. A shallow text can still make a
deeper result; the store checks that independently. WebAssembly has a fixed
stack and retains lower limits of 72 expression edges and 32 syntax levels.

Saved expressions use a table of handles. Owned containers are different:
they can escape the call and be cloned or dropped on the caller's stack.
The limit is 256 containers, including both outer saved items and inner
value lists on the same path. Python converts containers with an explicit
agenda; a cycle necessarily exceeds the same bound. C checks before copying
a borrowed list and dismantles owned lists iteratively.

The ordered matcher used to keep a continuation for each sibling. Even a
single row of a matrix could therefore exhaust the stack. It now stores
pending matches, choices and binding undo marks on the heap. Pattern
compilation counts up to 32,768 **occurrences**, not distinct handles:
compiling a shared subtree expands it at every use. The integration matcher
has its own fixed rule language, not user-supplied ordered patterns.

## One stack per active entry

`Workspace::run` covers the Rust API, including operations that bypass
registry dispatch, and the Python and C bindings. Parallel helpers enter
before claiming chunks. Merely enlarging the default worker stack would
not protect the main thread. Sending calls to a different thread would
require `Send` on callers and results and would change callback context,
recorded steps, interrupt ownership and panic handling. Instrumenting
individual recursive functions would miss cross-crate paths and infallible
visitors. Rewriting every visitor is unnecessary for bounded paths.

A scoped `corosensei` call switches stacks on the same thread. Nested engine
entries reuse the active stack. The scoped parent handle lets Python callbacks
run on the original stack; this matters in particular for CPython 3.14.0,
which can abort when it checks the wrong stack bounds. A callback can in turn
enter the engine without overwriting the suspended call. Unwinding propagates
to the caller and a scope guard restores the previous stack state. `Run`
continues to check the same cancellation token and budgets. No lock spans
the call. Mapping a stack on every entry was too expensive; each thread caches
one shallow mapping. Threads may borrow a spare without waiting on its lock,
including in a process forked while another thread held the lock. Python
reinstalls its signal watcher in the child if it owned the wakeup descriptor.
Checkpoints and sampled node reads flag deep calls so
that their mappings are released on return, not kept resident. The checks
near the end of the reserve are a last guard, not a build-dependent input
limit. Windows on ARM64 lacks `corosensei` support and uses `stacker`'s
Windows fibers instead. Both stack libraries and `scoped-tls` offer MIT or
Apache-2.0 licensing. No stack-switch assembly or unsafe code is needed here.

## Application and independent recursion

Expression height bounds traversal of a *given* body, not evaluation of an
untyped function that applies itself. A cycle of beta reductions need not
publish any deeper node. The application walk charges one level per body
edge and two per application, up to the same 20,480 levels in both builds.
An unchanged direct self-application can be refused immediately. Budget for
an outer traversal, the dynamic chain and a final body on the **same** stack,
not a fresh stack per application. The extracted checker retains its own
bounds on owned proofs; the real-root singleton check also bounds degree
before constructing the recursive remainder chain.

Time is a separate constraint. A shared graph may have exponentially many
printed occurrences. Check the budget while emitting them, even when a
repeated argument is copied from the output buffer. Workspace import and
unit detection visit each distinct handle once. Generating fresh binder
names once per print, padding power-tower rows once, and forming one chain
rule product for a run of sines, cosines or exponentials avoid retaining or
rebuilding all the intermediate prefixes.

## Measuring the reserve

Run `cargo test -p verin-session --test session -- --ignored --nocapture`
and repeat with `--release`. The slow test uses a fresh stack per operation
and shape. It measures the resident bytes released by dropping just that
mapping, including setup, fixed frames and page rounding. It divides by
edges (twice the layer count for the first two shapes), rounding up. This
is a sampled upper estimate of bytes per edge, not a count of Rust frames.
The test uses 768 layers to amortize fixed costs, including the solver's
bounded recursive searches. `expand` forces the deferred answer. The
example `nesting` runs one case in isolation; for example:

```
cargo run -p verin-session --example nesting -- print function 10000 worker
```

The largest estimates were 12,630 bytes per edge in debug and 5,910 in
release. Twice 20,480 × 12,630 bytes is 493.4 MiB. Reserve 512 MiB of
virtual address space, demand paged. The test requires that factor of two
for **each** measured shape. This covers the outer walk, dynamic chain and
last body of an application too: the recursive application estimate of
4.4 KB per level plus two measured body walks is below this budget.

The columns below give maxima across the six shapes in both the isolated
probe and the test harness, and results at 10,000 layers. In order:
`x + sin(e)`, `x * sin(e)`, `x^e`, `sin(e)`, a lambda,
and an implication. `+` means the operation returned, not that an arbitrary
symbolic problem was solved completely. `–` means a mathematical or output
restriction described below, **not** a depth error. Both builds gave the
same results on the main thread and a worker.

| Operation | Debug B/edge | Release B/edge | 10,000 layers |
|---|---:|---:|:---:|
| `parse` | 5,824 | 3,926 | `++++++` |
| `rust` | 43 | 43 | `++++++` |
| `print` | 2,304 | 1,366 | `++++++` |
| `latex` | 2,859 | 1,472 | `++++++` |
| `code` | 2,560 | 1,771 | `++++++` |
| `pretty` | 4,139 | 3,542 | `++++++` |
| `compare` | 192 | 192 | `++++++` |
| `hash` | 43 | 43 | `++++++` |
| `free` | 43 | 43 | `++++++` |
| `substitute` | 10,475 | 662 | `++++++` |
| `apply` | 1,152 | 1,024 | `++++++` |
| `differentiate` | 10,198 | 1,195 | `++++––` |
| `expand` | 10,710 | 1,750 | `++++––` |
| `factor` | 86 | 43 | `++++––` |
| `simplify` | 5,056 | 555 | `++++++` |
| `evaluate` | 5,035 | 5,910 | `––––––` |
| `save` | 6,976 | 704 | `++++++` |
| `load` | 6,976 | 704 | `++++++` |
| `lean` | 2,091 | 1,088 | `++–+––` |
| `count` | 1,195 | 214 | `++++++` |
| `assume` | 8,470 | 747 | `++++++` |
| `replace` | 6,720 | 939 | `++++++` |
| `series` | 12,608 | 2,667 | `++–+––` |
| `limit` | 12,630 | 2,688 | `++++++` |
| `solve` | 12,267 | 1,835 | `+++++–` |

The expressions contain free symbols, so guaranteed numeric evaluation
refuses them. Lambda and logical inputs are not scalar polynomials, nor
supported derivative, series or Lean terms. A chain of implications isn't
an equation for `solve`. The power tower needs an unsupported logarithmic
series, and its expanded Lean domain obligations exceed a million parts.
The latter is an output bound: each obligation can repeat a whole subtree.

The Python construction loop also accepted all six shapes, including the
parsed lambda. Each operator returns to the caller before the next one;
the engine work is the construction or parsing measured above. At a million
layers all shapes failed with an explicit nesting error in both builds on
both threads. For operations on prebuilt expressions this happens at input
construction, before dispatch. Loading an independently encoded expression
tests the publication check without constructing the input first.

As a closed numerical control, 10,000 sines applied to 1 produced an
approximation beginning `0.01731362112` in both builds on both threads.
On a 30-step shared graph built by `e = sin(e) + cos(e)`, all four text
forms stopped at a 20 ms budget instead of traversing the expanded tree.
For the 56 ordinary kernel cases with a nonzero engine allocation counter,
peak accounted bytes were unchanged by widening the field: the extra byte
fits in existing padding on the measured 64-bit target.
