# Parallelism (proposed 2026-12-17)

How heavy operations use several cores. **Proposed, not approved**; the
decisions for the user are listed in [open questions](open-questions.md#parallelism-2026-12-17-proposed).
Built so far, on the `parallelism` branch: the multi-modular integer
determinant, which runs its primes on `run.threads()` workers (see
[the prototype](#prototype-the-multi-modular-determinant)). Nothing else
changed: no new setting, no kernel change, no dependency.

## What is already decided

These constrain everything below and are not reopened:

- One `ctx` per thread; workspaces are shared safely; **results are
  identical for any number of threads** ([architecture](architecture.md#rust-and-c-surface-approved-2026-12-16)).
- `threads` is a setting ([settings](settings-workspaces-cache.md#settings));
  `Settings::default()` has `threads: 1`, and `Run::threads()` carries it into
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
   runs. Tests and benchmarks run on one thread unless they say otherwise.
7. **Defaults**: Rust and C keep `1`; Python defaults to the performance
   cores (proposed); tests, benchmarks, and gates force `1`.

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
| invocation key | `hash(caller's invocation, index)`, so fresh symbols a task makes depend on its position, never on the thread it ran on |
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

**Measured** (`crates/cedar/examples/parallel_determinant.rs`,
[measurements](../measurements/2026-12-17-parallel-determinant.md)), on a
loaded machine only, so inconclusive: starting scoped threads per call cost
23 to 29 µs for one worker and 67 to 140 µs for four; dispatching to
persistent threads cost 10 to 13 µs and 43 to 73 µs. Both are tens of
microseconds, and the two runs disagree on which is cheaper for several
workers. To repeat on a quiet machine. The pool is proposed regardless of
the outcome, for the budget (nesting) and for warm per-thread caches, not
only for dispatch cost.

**Proposed:**

- **One pool per process**, not per workspace: cores belong to the process,
  and tests make a workspace per test. Started lazily by the first map that
  passes its threshold with `threads > 1`, so programs that never go
  parallel never start a thread. Threads park when idle. After a `fork()`
  (Python's `multiprocessing`) the child sees a different process id and
  starts a fresh pool.
- **The calling thread works too.** A map with `t` threads asks for `t - 1`
  helpers and runs tasks itself until none are left. It then waits only for
  its own tasks.
- **A budget, not work stealing.** The pool holds as many helper tokens as
  threads it can run (the largest `threads` asked for, capped at the core
  count). A map takes `min(t - 1, free tokens)` helpers and returns them when
  its tasks are claimed. A nested map finding no free tokens runs on its own
  thread, so nesting never oversubscribes and never deadlocks (the caller
  always makes progress).
- Load balance within a map is already handled: workers claim chunks of
  about a quarter of their fair share from an atomic counter
  (`parallel.rs:60`).
- Panics in a task are caught on the worker and resumed on the caller, as
  `thread::scope` does today.

**Why not rayon.** Rayon would bring work stealing and a tuned pool, but a
thread waiting in `join` runs *unrelated* stolen tasks on its own stack.
Cedar keeps per-thread state that must not be re-entered by an unrelated
task: the recording buffer (`recording/mod.rs:169`), per-thread caches held
across calls (`algebraic-numbers/src/cache.rs:18`, a `RefCell` of `Rc`s;
`elementary-functions/src/enclosure/complex.rs:68`), and the Python binding's
thread state (`python/src/thread.rs:32`). With the design above a thread
only ever runs tasks of the map it is waiting for, exactly as it would
sequentially. Rayon also adds an outside dependency to `execution`, which
sits under everything. The pool needed is about 150 lines of `std`
(`Mutex`, `Condvar`, atomics). Revisit if measurements show the simple pool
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
   blocks, and the chunks never depend on `threads`. A computation that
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
- **Speculation** needs a per-map cancellation flag that workers check
  alongside the user's: `Run` gains a child with its own flag (an
  `execution` change, proposed with the pool).

## Measurement

- **Instructions sum over threads** (the process counter), so they measure
  CPU work, and parallel code is judged exactly as today: a parallel site
  must not raise instructions beyond its coordination overhead (measured:
  +0.03% to +2.5% for the determinant at 2 and 4 threads).
- **Wall time** shows the speedup and is recorded only on a quiet machine
  (1-minute load below 4, no gate running), never during gates.
- **`just bench --threads N`** (proposed): runs the workloads with
  `threads = N` and reports, per workload, threads, wall time, CPU time
  (user plus system, from the same `proc_pid_rusage` call; the counter crate
  reads it but does not expose it yet), instructions, cycles, and parallel
  efficiency (CPU time / wall time / N). The default stays `--threads 1`, so
  baselines and stored references are unchanged. Parallel rows have their
  own baselines, judged on instructions; wall time is shown only when quiet.
- **Tests run on one thread** (`Run::unlimited()` and `Settings::default()`
  already are). Parallel paths are tested in the slow tier with at most 4
  threads, so lanes never oversubscribe. Per-thread allocation counts miss
  pool workers' allocations; parallel tests do not judge allocations.

## Defaults

| Who | `threads` default | Why |
|---|---|---|
| Rust and C embedders | 1 (as built) | a library must not start threads its host did not ask for |
| Python users | the performance cores (proposed) | interactive use on an otherwise idle machine; results are identical anyway |
| tests, `just bench`, gates | 1, forced by the harness | instruction baselines and a shared machine |

Efficiency cores are left out of the Python default: workers claim chunks
as they go, so an efficiency core only takes fewer, but tasks are large (a
whole prime's elimination), and the last one to finish on a slow core sets
the wall time. Where the
number of performance cores can't be read safely (it needs a `sysctl` on
macOS), `available_parallelism()` is used. An environment variable
`CEDAR_THREADS` (proposed) overrides it, so the harness and lanes force 1.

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
2. **Polynomial multiplication, so `expand`.** Large sparse products split
   by rows of the smaller factor into fixed chunks, each a Johnson-heap or
   sorted product, merged in chunk order by a fixed tree (or Monagan and
   Pearce's parallel heap, which assigns output ranges). *Change:* a
   parallel branch in `multivariate/product.rs` above about a million term
   products; nothing in the kernel. Dense univariate products: Kronecker
   substitution, then parallel blocks.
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
5. **Gröbner bases.** Today Buchberger with sugar (`groebner/`): S-pair
   reductions of one degree are independent but the basis grows between
   them, so the win needs F4 (parallel sparse row reduction modulo `p`) or
   the modular approach (bases modulo several primes, then rational
   reconstruction and a check). *Change:* a new algorithm first; then like 1.
6. **Checking independent claims.** Sample points and separate claims are
   independent; the checker evaluates expressions. *Change:* worker contexts.
7. **Lean replay.** Claims are already batched into one Lean process per
   call. Several processes on chunks would help large batches, but each loads
   Mathlib (gigabytes), so at most two. *Change:* only in `cedar-lean`.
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
| `execution/src/parallel.rs:17` | tasks may fail only with `Interrupt` | generic error type, first error by position |
| `execution/src/parallel.rs:90` | spawns threads per call | the pool and its token budget |
| `execution/src/run.rs:40` | no child `Run` with an extra flag | `Run` child for speculative searches |
| `kernel/src/ctx/mod.rs:94` (`with_settings`) | a nested settings scope changes `Settings.threads` but not `Run::threads()`, so `threads` set inside an engine call has no effect; the bindings copy one into the other (`python/src/engine.rs:32`, `c/src/context.rs:94`) | make `Run::threads()` the single source, read at the boundary, or have `with_settings` derive a `Run` when limits or threads change |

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

`cedar_linear_algebra::exact::multimodular` (built on this branch): the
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
Wall-time speedup on 2 and 4 threads: **pending a quiet machine** (every run
so far was at load 28 to 38).
