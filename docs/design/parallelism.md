# Parallelism (2026-12-17; partly decided)

How heavy operations use several cores. Decided 2026-12-17: the default of
2 threads, and the technical choices are the thread
budget with the caller working too (no rayon), smallest-position-wins for
searches, the `Run` as the one source of `threads`, and `just bench
--threads N`. The rest is **proposed**; open items are in
[open questions](open-questions.md#parallelism-2026-12-17-proposed).

Built: the multi-modular integer determinant (the `parallelism` branch,
see [the prototype](#prototype-the-multi-modular-determinant)); on
`parallelism-2`, the thread budget, `first_in_order`, `Run::child`, errors
of any type in `map_in_order`, and the default of 2.

## What is already decided

These constrain everything below and are not reopened:

- One `ctx` per thread; workspaces are shared safely; **results are
  identical for any number of threads** ([architecture](architecture.md#rust-and-c-surface-approved-2026-12-16)).
- `threads` is a setting ([settings](settings-workspaces-cache.md#settings));
  `Settings::default()` has `threads: 2`, and `Run::threads()` carries it into
  the engine. `result_key` excludes it: threads never change a result, so the
  disk cache ignores them.
- A C context is used by one thread at a time; cancellation is the one call
  from another thread ([C API](c-api.md#threads)).
- Python releases the GIL for engine calls; operator fast paths keep it
  ([open questions](open-questions.md)).
- Recording buffers steps per thread and hands them over at scope ends
  ([certification](certification.md#recording), `crates/checking/src/recording/mod.rs`).
- Tests count instructions per process and allocations per thread
  ([architecture](architecture.md#test-timing-approved-2026-12-17)).

## Summary

1. **Two levels.** Most of the win is in *numeric cores* (modular images,
   polynomial products, elimination), which take only a `&Run` and never
   touch expressions. They parallelize today with `map_in_order`, with no
   kernel change. *Expression-level* parallelism (integration term by term,
   simplification candidates, checking claims) needs worker contexts, which
   need one kernel change and one recording change.
2. **One process-wide pool**, started lazily, that the calling thread joins.
   A budget of helper tokens keeps nested maps from oversubscribing. No work
   stealing across unrelated maps, and no rayon.
3. **Parallel only above a cost estimate** in each site's own unit (row
   updates, term products), at least ten times the dispatch cost. Below it,
   one comparison, and nothing is touched.
4. **Determinism by construction**: tasks are split by the input alone,
   each task runs in a context derived from its position, results and steps
   are merged in input order, and "first success" means first *by position*.
5. **Limits and cancellation are shared**: workers check the caller's `Run`.
6. **Measurement**: instructions sum over threads (CPU work, judged as
   today); wall time and parallel efficiency are reported only from quiet
   runs. Tests and benchmarks use the same default as the engine.
7. **Defaults**: Rust, C, Python, tests, and benchmarks use `2` unless
   configured otherwise.

## Two levels

| Level | Workers get | Examples | Kernel change |
|---|---|---|---|
| Numeric core | `&Run` only (limits, cancellation, memory counter, threads) | modular determinant, modular gcd images, polynomial products, elimination over `Z/p` | none |
| Expression level | a worker `Ctx` on the same workspace | integrating a sum term by term, simplification candidates, checking independent claims | `Ctx` forks; ordered recording |

The numeric level is where Mathematica and FLINT get their multicore wins,
and it is cheap to make deterministic: tasks are pure functions of plain
data. Areas should push heavy work down to this level before reaching for
worker contexts.

## Worker contexts

`Ctx` is already `Send + Sync` (tested by `contexts_can_be_shared_with_workers`
in `crates/linear-algebra/tests/linear-algebra/operations/determinant.rs`,
to move to the kernel's tests with the kernel change): it holds the
workspace, an `Arc` of the settings, the `Run`, an `Arc<dyn Recorder>`, the
invocation key, and the assumed-facts scope, all shareable. What is missing is a way to give each
task its *own* context with the right pieces.

**Proposed kernel API** (Rust only, names proposed):

```rust
ctx.map_in_order(&items, |task: &Ctx<'_>, index, item| -> Result<R, Error> { ... })
```

Each task's context is a fork of the caller's:

| Part | In the task's context |
|---|---|
| workspace | the same (interning is concurrent and one-result) |
| settings | the same `Arc` |
| `Run` | the same: limits, clock, cancellation, engine memory counter |
| invocation | a SHA-256 digest of the caller's invocation and the index, so fresh symbols a task makes depend on its position, never on the thread it ran on |
| assumed facts (`.assume`) | the same `Arc<AssumedScope>`; its memo is behind a `Mutex` (`ctx/assumed.rs:27`), correct when shared, and per-task memos are an option if it contends |
| recorder | a **task recording**, one per task, appended to the caller's recording in input order after the map |

**The sequential path uses the same forks.** With `threads = 1` the tasks
run one after another on the calling thread, each in its forked context, so
fresh-symbol identities and recorded steps are the same as with 8 threads.
That is what makes "identical for any number of threads, including 1" hold
by construction rather than by testing alone.

**Recording.** Today each thread appends to a thread-local buffer, and the
recording receives buffers "in the order threads handed them over"
(`crates/checking/src/recording/mod.rs:169`, `steps()` at 201). With worker
threads that order is scheduling, and on a persistent pool thread the steps
would sit in the worker's buffer until something flushes it. Proposed: the
`Recorder` trait (`crates/kernel/src/registry/mod.rs:56`) gains

```rust
fn task(&self) -> Arc<dyn Recorder>;          // an empty recording for one task
fn append(&self, task: &dyn Recorder);        // its steps, at the end of this one
```

`Ctx::map_in_order` gives each task `recorder.task()` and, after the map,
calls `append` for each task in input order (a recorder appends only task
recordings it made, so `Recording` finds its own type through `Any`) (only up to the first failing
position, as below). `Recording` implements both with its existing
`Buffer::append`. Recording off costs nothing: no task recordings are made.

**Citations are not a blocker.** A construction's citations are a `RefCell`
on the stack of that one construction (`construction.rs:36`, created at
`ctx/construct.rs:125`), never shared between threads.

**Errors.** Tasks return `Result<R, Error>`, not only interrupts. The first
error *by position* wins, as for interrupts today: `map_in_order` becomes
generic over the error type (`E: From<Interrupt>`) in `execution`.

**Python.** Workers never hold or need the GIL, with one exception: a
`Function.from_python` reached from a worker takes the GIL for that call,
which is correct (the caller released it) but serializes; sites that may
call Python code can tell from the registry and stay sequential. Python
operator fast paths keep the GIL, so they must never start a parallel map;
they are single constructions, always below every threshold.

## Pool

**Measured** (`crates/verin/examples/parallel_determinant.rs`,
[measurements](../measurements/2026-12-17-parallel-determinant.md)), on a
loaded machine only, so inconclusive: starting scoped threads per call cost
23 to 29 µs for one worker and 67 to 140 µs for four; dispatching to
persistent threads cost 10 to 13 µs and 43 to 73 µs. Both are tens of
microseconds, and the two runs disagree on which is cheaper for several
workers. To repeat on a quiet machine. The pool is proposed regardless of
the outcome, for the budget (nesting) and for warm per-thread caches, not
only for dispatch cost.

**Built (2026-12-17, `crates/execution/src/parallel/`):**

- **One thread budget per process** (`ThreadBudget::process()`): helper
  threads beyond the callers' own, one fewer than the hardware threads the
  system offers. Not per workspace: cores belong to the process, and tests
  make a workspace per test. Tests that must see real concurrency use their
  own `ThreadBudget::new(n)`.
- **The calling thread works too.** A map with `t` threads asks for `t - 1`
  helpers, runs tasks itself until none are left, then joins its helpers.
- **A budget, not work stealing.** A map takes `min(t - 1, free helpers)`
  and returns them when it ends (also by a panic). A nested map, or one from
  another host thread, that finds none free runs on its own thread, so
  nesting never oversubscribes and never deadlocks (the caller always makes
  progress). Tested: nested maps under a budget of 3 never run more than 4
  tasks at once.
- Load balance within a map: workers claim chunks of about a quarter of
  their fair share from an atomic counter.
- Panics in a task propagate to the caller (`thread::scope`).

**Helpers are scoped threads started per call, not persistent threads.**
A persistent thread can only run a job that owns its data (`'static`), but
a map's tasks borrow the caller's items, closure, `Run`, and (for worker
contexts) `&Workspace`. Safe Rust lends a stack borrow to another thread
only through `std::thread::scope`; a persistent pool running borrowed jobs
needs `unsafe` lifetime erasure (what rayon and crossbeam do inside), and
the workspace forbids `unsafe` outside the one audited test crate. Starting
threads costs tens of microseconds (measured above, loaded), which the
thresholds already absorb, and per-thread caches start cold in each call.
**Open:** whether a persistent pool is worth one audited `unsafe` block
(about 30 lines, specified Anneal-style); decide once quiet-machine
measurements show what starting threads costs against real workloads.

**Why not rayon.** Rayon would bring work stealing and a tuned pool, but a
thread waiting in `join` runs *unrelated* stolen tasks on its own stack.
Verin keeps per-thread state that must not be re-entered by an unrelated
task: the recording buffer (`recording/mod.rs:169`), per-thread caches held
across calls (`algebraic-numbers/src/cache.rs:18`, a `RefCell` of `Rc`s;
`elementary-functions/src/enclosure/complex.rs:68`), and the Python binding's
thread state (`python/src/thread.rs:32`). With the design above a thread
only ever runs tasks of the map it is waiting for, exactly as it would
sequentially. Rayon also adds an outside dependency to `execution`, which
sits under everything. The budget needed is about 100 lines of `std`
(atomics and `thread::scope`). Revisit if measurements show the simple pool
losing to rayon on real workloads.

## Grain and threshold

Every parallel site estimates its work in its own natural unit before
deciding, and goes parallel only when the estimate is at least ten times the
dispatch cost (so overhead stays under a tenth):

| Site | Estimate |
|---|---|
| multi-modular determinant | primes · n³ / 3 row updates (built: `PARALLEL_MINIMUM_MULTIPLICATIONS = 2^15`, about 1 to 2 ms) |
| polynomial product | term products (the two factors' term counts multiplied), times the coefficient size in limbs |
| modular gcd | primes in a batch · the image cost (terms · degree) |
| elimination by row blocks | rows below the pivot · row length · entry cost, per pivot step (a barrier per step, so a higher bar) |
| expression-level maps | the arguments' node counts; only clearly large inputs |

- The decision is made **before** touching the pool: with `threads = 1` or a
  small call the cost is one comparison, so the per-call overhead target is
  untouched.
- **Grain is by input, never by thread count:** the tasks (primes, blocks,
  chunks) are the same whatever `threads` is; only how many run at once
  changes. The threshold, too, compares the *work* with a constant; it never
  changes what is computed.
- Constants are calibrated per site from instruction counts (stable under
  load) and the measured dispatch cost, and recorded beside the constant.

## Determinism

The rules, each enforced in `Ctx::map_in_order` or by review:

1. **Tasks depend only on the input.** The number of primes, the row
   blocks, and the chunks never depend on `threads`. (The polynomial product
   chunks by the factors' sizes on any thread count.) A result that is
   unique (a determinant, a product, a gcd up to its normalization) would
   stay identical even if the work adapted to `threads`, but tasks still
   follow the input, so that one-thread runs exercise the same code. A computation that
   adapts (Brown's gcd stops when the images stabilize) adapts in batches of
   a size chosen from the input, checking after each batch.
2. **Each task runs in a context derived from its position** (invocation
   key, task recording), also when run sequentially.
3. **Results and steps are merged in input order.** Reductions combine in a
   fixed order (CRT in prime order, sums in term order), never in completion
   order. Floating-point accumulation in completion order is never allowed.
4. **Handles are not values.** Node indices are assigned by an atomic
   counter (`store/arena.rs:47`), so with several threads the same structure
   gets a different handle *value* from run to run. `Expr` has no `Ord`, and
   the canonical order is structural (`ctx/order.rs`), but the `IdMap` and
   `IdSet` tables (`kernel/src/id_map.rs`, a fixed-seed hash of the handle
   value, used across the areas) iterate in an order that follows handle
   values. Iterating one to build output leaks interning order into results:
   history-dependent already on one thread, scheduling-dependent on several.
   The property test below catches it.
5. **Property test** for every parallel site: the result (by content hash
   and text), its recorded steps, and its fresh symbols are identical for
   `threads` = 1, 2, and 4, in fresh workspaces. Slow tier.

**"First success wins" searches** (integration methods, Rubi alternatives,
simplification candidates): the answer is the one the sequential loop
would return, the success with the **smallest position**. In parallel,
later candidates run speculatively; when task `i` succeeds, tasks after `i`
are cancelled (a per-map flag, not the user's token), tasks before `i` must
finish (one of them may still succeed and win), and recorded steps are kept
for tasks up to the winner, as in the sequential run. "Fastest success wins"
is rejected: it breaks the approved rule. "Best by score" searches pick the
smallest `(score, position)`.

What is *not* identical across thread counts, by design: which handle value
a node gets, the workspace's contents after the call (speculative tasks
intern nodes the sequential run never built), engine memory peaks, and
time.

## Limits and cancellation

Workers check the caller's `Run`, so:

- **Ctrl-C and C cancellation** set the caller's token, which every worker
  reads at its next `check` (between chunks and inside tasks).
- **Time limits** use the caller's clock; every worker stops at the same
  deadline.
- **`memory_limit_engine`** is already an atomic counter shared by the
  workspace and every `Run` on it, so it sums over workers. Tasks with large
  working buffers (an `n × n` residue matrix per prime) should account them
  there, since `threads` copies are live at once.
- **`memory_limit`** (process resident size) is sampled through an `Arc`
  shared by clones of the `Run`, so sampling stays rate-limited.
- **Which interrupt is reported:** the first by position, as now. Which
  tasks finished before a time limit is timing-dependent, as it is
  sequentially. For resuming, finished tasks' results are kept by position.
- **Speculation** (built): `Run::child()` gives a run with the same limits
  that can also be stopped by its own token, without cancelling the
  caller's. `first_in_order(run, items, |run, index, item| ...)` hands each
  task such a child and stops every task after a position that decides the
  search (a success, or an error before any success); a stopped task
  reports `Cancelled`, and its result is discarded.

## Measurement

- **Instructions sum over threads** (the process counter), so they measure
  CPU work, and parallel code is judged exactly as today: a parallel site
  must not raise instructions beyond its coordination overhead (measured:
  +0.03% to +2.5% for the determinant at 2 and 4 threads).
- **Wall time** shows the speedup and is recorded only on a quiet machine
  (1-minute load below 4, no gate running), never during gates.
- **`just bench --threads N`** runs each workload with that thread budget
  (default: 2). It reports instructions, cycles (via IPC and in JSON),
  and process CPU time (user plus system) where the platform exposes it.
  On quiet runs it also reports wall time and parallel efficiency
  (CPU time / wall time / N). Non-default thread counts use separate
  local baselines; stored external references are unchanged.
  `just bench --compare main --threads N` uses the same budget on both sides.
- **Tests run with the default, 2 threads** (decided 2026-12-17, see
  [defaults](#defaults)); the regular tier stays below the thresholds, so
  its instruction baselines and the 1 ms budget are unaffected. Parallel
  paths are compared across 1, 2, and 4 threads in the slow tier. Per-thread allocation counts miss
  pool workers' allocations; parallel tests do not judge allocations.

## Defaults

The default is 2
everywhere: Python, Rust, and C (`Settings::default()`), `Run::unlimited()`,
the test runner, and `just bench` (`verin_execution::DEFAULT_THREADS`). So
every parallel site is exercised by the ordinary tests and benchmarks;
regular-tier tests stay below the sites' thresholds and so run on one
thread in practice. The property tests that compare 1, 2, and 4 threads
stay in the slow tier.

Considered before the decision, for later: the performance cores for
Python users (efficiency cores take fewer chunks, but a large task that
lands on one finishes last and sets the wall time), 1 for Rust and C
embedders (a library starting threads its host did not ask for), and an
environment variable `VERIN_THREADS` (still proposed) to override the
default.

## Where it pays

Ranked by expected win on heavy work; each with its algorithm and what must
change.

1. **Multi-modular linear algebra** (determinant, rank, inverse, linear
   solve over the integers and rationals). Images modulo independent primes,
   CRT in prime order, Hadamard bounds for the prime count, rational
   reconstruction for solutions. Embarrassingly parallel with a large grain
   (an `n³` elimination per prime). *Change:* none in the kernel; the
   determinant is built (prototype). Inverse and solve need the same
   structure (CRT plus rational reconstruction, with a fixed batch size).
   Single-thread, the method also beats Bareiss from size about 20.
   Solve and inverse (solve against the identity) use Garner CRT shared
   with determinant, reconstructing `det(A)·X` with a Cramer bound over
   `[A|B]`. Rank uses the largest modular rank once the primes' product
   exceeds the row-norm product; a full modular rank decides immediately.
   `just bench-linear-algebra` measures the dense crossover on instructions.

2. **Polynomial multiplication, so `expand`.** *Built (parallelism-2):*
   from `PARALLEL_MINIMUM_PRODUCTS` = 2^18 term products,
   `multivariate/product.rs` splits the left factor's rows into chunks of
   about 2^16 products (from the sizes alone, also on one thread), sorts
   each chunk's products (`map_in_order`), and merges the partials by key
   with a heap, equal keys in chunk order. On one thread this already beats
   the single Johnson heap: Fateman's `f·(f+1)`, `f = (1+x+y+z)^20`, took
   990M instead of 1,183M instructions and 223M instead of 643M cycles
   (2026-12-17, load 55, so cycles not wall time; `parallel_expand`
   example). Cost: partial products hold up to one copy of each chunk's
   share of the result. Slow-tier property test: products identical on 1,
   2, and 4 threads in both orders. Wall-time speedup pending a quiet
   machine. Still open: Monagan and Pearce's parallel heap (output ranges,
   no partial copies); dense univariate products by Kronecker substitution
   then parallel blocks.
3. **Multi-modular gcd and factoring.** Brown's gcd (`multivariate/gcd/brown.rs`)
   runs primes one at a time and stops when the images stabilize. Parallel:
   primes in input-sized batches, the stability test after each batch.
   Inside one prime the evaluation points are also independent
   (`gcd/modular.rs`). Factoring: modular images in parallel; Hensel lifting
   is sequential; recombination tries subsets, first success by position.
   *Change:* the adaptive loops become batch loops; nothing in the kernel.
4. **Elimination by row blocks** (Bareiss over polynomial entries,
   `domain/`), where each entry update is a polynomial product: rows below
   the pivot are independent within a step. A barrier per pivot step, so only
   for expensive entries. *Change:* the step loop; nothing in the kernel.
5. **Gröbner bases.** F4 and Buchberger's algorithm in
   turns (`groebner/`), on one thread. Candidates: the images modulo different
   primes (independent, like 1), the rows of one matrix, and the two
   algorithms themselves. *Change:* see the open choices of
   [Gröbner bases](groebner-bases.md).
6. **Checking independent claims.** Sample points and separate claims are
   independent; the checker evaluates expressions. *Change:* worker contexts.
7. **Lean replay.** Claims are already batched into one Lean process per
   call. Several processes on chunks would help large batches, but each loads
   Mathlib (gigabytes), so at most two. *Change:* only in `verin-lean`.
8. **Simplification candidates.** Independent rewrites scored and compared:
   the best by `(score, position)`. *Change:* worker contexts.
9. **Integration term by term.** Each term of a sum is independent, but the
   integrator's per-call state is not shareable: `citations` and Rubi state
   are `RefCell`/`Cell` (`integration/src/operation.rs:162`,
   `rubi/mod.rs:155`), as are the parameter field's conditions
   (`field/parameters.rs:29`), and `Dependence` is a mutable cache. Each task
   needs its own state, merged in term order. Most terms are cheap, so this
   rarely passes a threshold. *Change:* worker contexts, per-task integrator
   state.

## What must change in the kernel and around it

Blockers for expression-level parallelism, by file. None blocks numeric
cores.

| Where | What | Change |
|---|---|---|
| `kernel/src/ctx/mod.rs:27`, `:40` (`Ctx::new` is crate-private), `:77` (`nested` is private) | no way to make a task context carrying the recorder, invocation, and assumed scope | `Ctx::map_in_order` with forked task contexts (lands alone, as kernel changes do) |
| `kernel/src/registry/mod.rs:56` (`Recorder`) | no task recordings | `task()` and `append()` |
| `checking/src/recording/mod.rs:169`, `:201` | steps merge in hand-over order; steps of a pool thread wait in its buffer | implement `task`/`append`; task recordings flushed at the end of each task |
| ~~`execution/src/parallel.rs:17`~~ | tasks could fail only with `Interrupt` | done on `parallelism-2`: any `E: From<Interrupt>`, first error by position |
| ~~`execution/src/parallel.rs:90`~~ | no limit on helper threads across nested maps | done on `parallelism-2`: the thread budget (helpers are still started per call; see [pool](#pool)) |
| ~~`execution/src/run.rs:40`~~ | no child `Run` with an extra flag | done on `parallelism-2`: `Run::child` |
| `kernel/src/ctx/mod.rs:94` (`with_settings`) | a nested settings scope changes `Settings.threads` but not `Run::threads()` | decided: the `Run` is the one source of `threads`, as of the limits, read when a binding enters a call (`python/src/engine.rs:32`, `c/src/context.rs:94`); documented on `Settings::threads`, nothing reads `Settings.threads` inside the engine |

Not blockers, recorded so nobody rediscovers them:

- `construction.rs:36`: citations are per construction, on the stack.
- `ctx/assumed.rs:27`: the assumed-facts memo is a `Mutex`; shared safely.
- Pending values (`ctx/pending.rs`): two threads forcing one may both
  compute it; the first result is kept, equal by determinism.
- Per-thread caches (`algebraic-numbers/src/cache.rs:18`,
  `elementary-functions/src/enclosure/complex.rs:68`): correct; each pool
  thread warms its own.
- Area-level `!Sync` per-call state: `solving/src/operation.rs:144`,
  `checking/src/checkers/polynomial/variable.rs:24`,
  `algebra/src/convert/polynomial.rs:159` (an `Rc` memo),
  `calculus/src/series/coefficient.rs:23` (`Rc`). Each is per call; a site
  that parallelizes one of these areas gives each task its own.
- Handle-keyed `IdMap`s and `IdSet`s iterated for output (rule 4 under
  determinism).

## Prototype: the multi-modular determinant

`verin_linear_algebra::exact::multimodular` (built on this branch): the
determinant modulo the `k` largest primes below `2^63`, with `k` from twice
Hadamard's bound, combined in prime order by Garner's method into the
symmetric range. Primes run through `map_in_order` on `run.threads()`
workers above `PARALLEL_MINIMUM_MULTIPLICATIONS`, on the calling thread
below. `exact::rational::determinant` uses it from size 24
(`MULTIMODULAR_MINIMUM_SIZE`), so `ctx.determinant` of a large numbers-only
matrix takes this path end to end, with `threads` from the call's `Run`.

The worker context here is the `Run`: no expressions are touched in a task,
so no `Ctx` fork is needed, which is the point of the numeric level.

Tests (`crates/linear-algebra/tests/linear-algebra/`):

- `exact/multimodular.rs`: known values, the prime count, agreement with
  Bareiss; slow tier: identical results on 1, 2, and 4 threads with the
  parallel path forced (sizes 0 to 8, 1 to 5 limbs, a singular matrix), and
  cancellation on every thread count.
- `operations/determinant.rs`, slow tier: a 40 × 40 determinant through
  `ctx.determinant` with recording on, in fresh workspaces on 1, 2, and 4
  threads: identical text, content hash, and recorded steps.

Measurements: [2026-12-17-parallel-determinant](../measurements/2026-12-17-parallel-determinant.md).
Single thread, instructions (stable under load): the multi-modular method
uses fewer instructions than Bareiss from size 12 to 16 and fewer cycles
from about 20 (its 128-bit remainders run at a low IPC; Montgomery or
floating-point reduction would lower the crossover). At size 64 with
64-bit entries it takes a third of Bareiss's instructions (976 million
against 2,949 million). The parallel path adds 0.03% to 2.5% instructions.
Wall-time speedup on 2 and 4 threads: **not yet measured without contention**.

## Idea, not decided: larger than memory, and several computers

Noted 2027-01-01. Nothing here is planned or promised, and no interface depends on it.

- **Sums larger than memory.** FORM treats a sum as a stream of terms:
  rewrite each term, sort on disk, merge equal terms. That could suit
  polynomials and other long sums on one computer.
- **Other shapes than a long sum.** FORM keeps each term in memory, so it
  doesn't help with one huge nested expression. Very deep expressions need
  walks with a work list of their own instead of recursion, not a disk. Parts
  that occur many times need sharing that every operation keeps, and no
  expansion that nobody asked for. Huge matrices can be split into blocks. A
  huge tree with little repetition can be written to disk with each part
  before its users, and read once from front to back: enough for evaluation,
  substitution, and derivatives, but not for simplification, factoring, or
  equality, which jump around in the expression.
- **Products.** Storage for products larger than memory isn't worth building.
  A product is rarely long; what it expands into is. Products should stay
  factored unless someone asks for the expansion.
- **Sums and integrals of a product, by groups of variables.** Maybe. Factors
  that share no variable separate: the sum over `x` and `y` of `f(x)*g(y)` is a
  product of two sums. With factors that overlap, sum over one variable at a
  time and multiply only the factors that contain it; the order decides the
  size of what comes between. This is known from probability models as variable
  elimination. It needs limits that don't depend on the other variables, or a
  region that is split first, and for infinite sums and integrals a reason why
  the order may be changed.
- **Several computers.** This could pay for many independent problems, modular
  images, and searches split into cases. It wouldn't pay for everyday calls or
  for rewriting one expression step by step.
- **Checking instead of trusting.** An answer that comes with a certificate can
  be checked by the computer that asked for it, whoever computed it.

If it's ever taken up, the order would be: several cores, then no limit on depth,
then sharing kept everywhere, then sums on disk, then modular methods, then trees on
disk for operations that read them once, then several computers. What would keep it
possible: a piece of work that can be saved, sent, and repeated with the same result.
