# Architecture

## Layering (approved 2026-12-16)

- **Execution** sits at the very bottom: every long computation is cancellable
  and reports progress, so nothing can hang a user's session.
- **Arithmetic** sits on execution.
- **Polynomials never know expressions.**
- The **bindings** (Python, C, WebAssembly) and the **SymPy dialect** are
  siblings on top of the public Rust API. Nothing depends on the SymPy dialect.
- Units, frames, mechanics, and other toolkits plug in from outside the kernel
  (see [scope](scope.md)).

## Crates (approved 2026-12-16)

The first stage has 31 crates, each named `verin-<name>` (names only need to
be clear and unambiguous). From the bottom:

| Layer | Crates |
|---|---|
| No expressions at all | `execution`, `arithmetic` (integers, rationals, core ball and `Float` operations), `number-theory`, `polynomials` (optional FLINT backend, on by default in published wheels); proposed: `algebraic-functions` ([design](algebraic-integration.md)) |
| Kernel | `kernel`: also `Ctx`, the operation dispatch table, constructors for built-in functions, evidence levels, and the certificate record |
| Base | `core-functions`, registered into the kernel's construction table |
| Libraries and services | `rewriting`, `printing`, `parsing`, `format` (the binary formats), `storage`, `lean`, `checking` |
| Plug-ins | `units` |
| Areas | `sets`, `numeric`, `algebra`, `elementary-functions`, `conditions`, `linear-algebra`, `calculus`, `simplification`, `solving`, `integration` |
| Public API | `verin-api` (generated typed methods), `verin` (tiny: links the areas) |
| Build time | `declarations`, `generate` |
| Bindings | `python` plus the generated Python layer, `c`, `webassembly`, `hints`; later `sympy`; the Lean package (not Rust) |

**Rules that keep it fast to build at millions of lines.** We can always
couple more tightly later, one call at a time; loosening is the expensive
direction.

- **Areas call each other through `ctx`, never directly.** Each area registers
  its operations at startup; `ctx.decide(...)`, `ctx.simplify(...)`, and the
  rest dispatch to them. Areas compile only against the kernel, `polynomials`,
  `number-theory`, and `rewriting`. Areas may call each other in both
  directions.
- **Even add, multiply, and power go through the kernel.** The kernel owns the
  constructors (fixed identifiers, jump table); `core-functions` registers the
  rules, so nothing else compiles against it. Approved pending paired
  instruction-count measurements; if indirect construction costs measurably,
  core arithmetic moves into the kernel (the approved fallback).
- **Churning code lives above the foundation:** number theory has its own
  crate, each function's guaranteed-precision algorithms live in the area that
  owns the function, and the recorder, checkers, and certificate formats live
  in `checking`, called through `ctx`.
- **The top costs the same at 100 operations or 10,000.** `verin-api` holds the
  generated typed methods, one file per area, calling through the dispatch
  table, so it depends only on the kernel. `verin` only links the areas, runs
  their registrations, and checks that each declared operation has exactly one
  implementation. The Python layer (methods, signatures, type hints,
  docstrings) is generated Python over one native entry point; operators,
  construction, and printing are a small fixed set of native fast paths. The
  generic call path is measured against direct glue on real workloads; calls
  where it is measurably slower join the fixed set.
- **Declarations are a build-time input only.** `generate` reads
  `declarations` and writes committed source, rewriting only files whose
  content changed.
- **The kernel rarely needs touching.** `execution`, `arithmetic`, and
  `kernel` rebuild nearly everything when edited, so their interfaces are kept
  narrow and opaque, and features are designed to live in area crates that
  register through them. Iteration speed is the reason; kernel changes land
  with ordinary review (no freeze, approved 2026-12-19).
- **Tests follow behavior, not compilation.** Through `ctx`, a change can alter
  another crate's results without rebuilding it, so the gate selects tests
  from compile-time dependents and `ctx` callers (found in the source).
- Monomorphic code (also the Aeneas rule) compiles once in its own crate. Few
  procedural macros, no code generation in `build.rs`, no feature-flag
  combinations. Large rule bases are data, compiled by a step cached on their
  content hash, never generated Rust.
- Math is tested in Rust, per crate; the Python suite tests only the binding
  surface. Development builds link the engine dynamically.
- A crate splits by concept when its incremental build or test time crosses a
  budget. Every landing records the time from editing a leaf crate to its test
  result, and the build's critical path.
- Contributors can work in separate area crates and share one build cache across
  worktrees.

**Kernel change (2026-12-17, undefined functions):** one hook,
`RegistryBuilder::application_facts` (`ApplicationFactsHook`), called when an
application node (`f(t)` for a non-named head) is first built, gives it
facts or rejects its arguments. `verin-sets` registers it and reads the
head's declared domain (`Functions(codomain, arity)`); before, applications
had no facts at all (not even scalar). The hook's presence is part of the
registry fingerprint. Nothing else in the kernel changed: declared functions
are symbols.

**Static notation catalogues:** Special-function declarations generate a
name-sorted table of ordinary operations and their undecorated heads.
Spectral and decomposition catalogues use the same mechanism for operation-only
and head-only entries. The standard registry borrows a compile-time index and never
walks or validates its rows at startup. Name lookup checks the dynamic registry
first, then probes the static table using the same name hash. Static IDs are
row ordinals; reading by ID indexes a flat array of row references. Independently
assembled registries without a fixed index bisect their sorted tables. Only construction
or a descriptor query materializes a function descriptor. Variable arity is
independent of whether a row declares a head. Properties use the same keys as
dynamic entries; the registry fingerprint describes the same surface regardless
of how a head is registered. Notation operations with registry-local checkers or
cache policies still belong in the dynamic registry.

Generation checks the declared names and emits sorted special-function rows.
The full registry build test checks ordering, duplicate heads and operations,
collisions across the static and dynamic namespaces, and declaration coverage.
It also rebuilds the index from the registrar's rows with runtime hashing and
checks the resulting row references and slots against the compile-time data.
Independently assembled registries get those checks when they call the checked
`RegistryBuilder::finish`; the fast path is for fixed, tested configurations.

**As built (presentation views):** a plug-in can mark a call as a view of
its first argument, with distinct printing data. Ordinary construction and
forcing consume the underlying value; printing can retain the view. The
kernel does not know which units, if any, use it.

**As built (2026-12-17):** `storage` depends on `kernel`, `execution`, and
`format` (the shared format header and value encoding, split out of
`checking` so storage builds beside the checkers); the kernel
reaches it only through the `ResultCache` hook a host attaches to a workspace.

**Certificates (approved 2026-12-16):** a certificate is not an Expression. It is a
small generic record in the kernel: a registered kind, the claim it supports,
its mathematical payload as expressions, and the rule theorems it cites. Kinds
are registered by `checking` and their formats written by `format`, so
adding or changing a format rebuilds only those and the top.

## One public Rust API (approved 2026-12-15)

The native Python API, the C API, and every dialect are built on one public
Rust API. End users are expected to be in Python or another scripting language,
often through the C API.

- **No operator overloading in Rust.** Engine code uses named functions with an
  explicit context: `ctx.divide(&x, &x)`. Python operators live in the binding.
- **The call scope is a closure:** `workspace.run(options, |ctx| ...)`.
- The context type is `Ctx`, the variable `ctx`.

## Rust and C surface (approved 2026-12-16)

One mechanical mapping, generated from the declarations:

| Python | Rust | C |
|---|---|---|
| `e.simplify(method="trig")` | `ctx.simplify(e, SimplifyOptions { method: Trig, ..Default::default() })?` | `verin_simplify(ctx, e, &options, &result)` |
| `e.simplify.lazy()` | `ctx.lazy().simplify(e, options)?` | `verin_simplify_lazy(ctx, e, &options, &result)` |
| `x + y` | `ctx.add(&x, &y)?` | `verin_add(ctx, x, y, &result)` |

- Everything in Rust goes through `ctx`.
- Options are plain structs with defaults; C gets init functions.
- **Errors are values.** Rust returns `Result<T, Error>`, with `Error`
  mirroring the [error tree](errors.md) and carrying structured data. C
  returns a status code and a queryable error handle. Panics are reserved for
  bugs in Verin and become `InternalError` at the boundary; they never crash
  the host program.
- **C handles are plain 64-bit values** encoding the workspace, the node
  index, and the generation. Nothing is reference counted or freed; a handle
  from before `restart()` is rejected. Only workspaces and lazy computations
  being stepped need closing.
- Published C functions never change signature; new behavior arrives as new
  functions. A generic `verin_operation_call` lets other languages wrap
  everything from the declarations. No stability is promised yet.
- One `ctx` per thread; workspaces are shared safely; results are identical
  for any number of threads.

## The kernel (approved 2026-12-16)

A generic, math-free kernel:

- nodes and their store: interning, identity, generations;
- generic function properties: associative, commutative, identity element;
- the construction driver: rules, guards, construction errors;
- **registered fact slots** (domain, ring, dimension, and fact bits built in;
  further slots registered by plug-ins, so frames or units never require kernel
  changes);
- `Ctx`: the settings handle, the execution link, and the recording hook.

Outside the kernel: core functions (add, multiply, power, number folding), all
function rules and facts, the cache, the recorder, and the meaning of units and
rings.

**Rule:** core arithmetic rules are written only against the kernel's
interface, so they can move into the kernel later if measurement says so.
Built-in functions get fixed identifiers and a jump-table fast path. Overhead
is measured with paired instruction-count comparisons against direct calls.

Each check of a design against the bones asks: could frames, units, and
mechanics plug in later without touching the kernel?

## Operation declarations (approved 2026-12-16)

Every public operation is declared once, as Rust data in a declarations crate:
name, parameters with types and defaults, result type, lazy form, claim kind,
certificate kind, and checkers. A Rust generator program (run by
`just generate`) produces:

- the Rust API methods;
- the Python layer and type hints;
- the C functions, the header, and a generic `verin_operation_call`;
- documentation page skeletons;
- cross-binding reachability tests.

Generated output is committed with a do-not-edit header, and the gate runs
`just generate --check`. Crate names are open.

**As built (2026-12-17):** one file per area in `crates/declarations/src/areas/`;
generated Rust is one extension trait per area on `Ctx` (`use verin_api::*`),
every operation has an options struct even when empty, expressions pass by value
(`Expr` is a `Copy` handle), and only changed files are rewritten so unchanged
areas never rebuild. Python calls one native entry point,
`_verin.call(name, ...)`. `str`, `repr`, and `print(form)` are binding-level
methods over the `to_text` operation (name pending approval), so `print` can keep
its approved shape: print, then return the expression. Rust type names
(`<Area>Operations`, `<Operation>Options`, `LazyCalls`, `Lazy`) are pending
approval.

**As built (2026-12-18):** [`docs/reference/operations`](../reference/operations/index.md)
contains one generated reference skeleton per area: published entry points,
parameters, defaults, result, and declared claim. `just generate --check`
checks these files alongside the bindings. The generated reachability suites
check public Python entry points (including their lazy/report variants) and
link every published typed C operation, lazy variant, and options initializer.
For every declared operation the generator emits a runnable public call in
Rust, Python and compiled C using small operands valid for all three bindings.
Representative cases also compare exact results, including typed and by-name
C calls. These are binding contracts, not a second suite of mathematical
algorithms. The [eager Python recording reference](../reference/operations/recording.md)
is generated from the declarations used by its Python wrappers and stubs.

## Functions and dialects (approved 2026-12-16)

- Dialects own their own functions; the kernel has no "raw" mode.
- Functions are Expressions. Definitions are plain descriptors (tables of
  function pointers) for the jump-table fast path, with a Rust trait on top for
  user-defined functions.
- The C API has typed generated functions plus the generic entry point.
- "Did you mean" hints for other systems' spellings live as data outside the
  engine, in one crate every binding links.
- Rubi's rules run on the shared rewriting crate, which is designed with Rubi as
  its hardest case, including compiling rule sets into decision trees.
- One default workspace per Python process; settings scopes per thread and
  async task.
- LGPL accelerators (GMP, FLINT) (approved 2026-12-21): on by default in the
  published Linux and macOS Python wheels, dynamically linked and bundled with
  their license texts and source; Windows wheels follow once the build works.
  The Rust crates, the C library built from source, and WebAssembly default to
  the pure-Rust kernels, which stay reasonably competitive. Gates run the shared
  tests on both backends, and results must be identical. See
  [GMP arithmetic and redistribution](gmp-backend.md).

## Repository (approved 2026-12-16)

Verin lives in a fresh repository. The symrs codebase is reference only.

Branches land through the merge gate: see [landing a branch](../landing.md).

## Verification-friendly code

Approved 2026-12-16 (tentative choice of tools: Aeneas plus Anneal). Lean
certificates check results, so code whose answers are always checked gains
little from proofs. Aeneas and Anneal go where certificates can't reach.

| Crate | Tool | What is proved |
|---|---|---|
| `arithmetic` | Aeneas; Anneal for any unsafe fast paths | integers, rationals, ball rounding, correctly rounded `Float` |
| `lean` | Aeneas | the translation from expressions to Lean terms preserves meaning |
| `polynomials` | Aeneas, core only | add, multiply, divide (search algorithms are covered by certificates) |
| `checking` | Aeneas, the exact checkers | multiplying back, substituting solutions |
| `kernel` | Aeneas and Anneal, chosen parts | canonical ordering, equal nodes hash equally; concurrent interning if unsafe |
| `elementary-functions`, `numeric` | Aeneas, later | guaranteed-precision algorithms and enclosures |

Not targets: `execution` (mostly concurrency: model checking and property tests
instead), `storage`, `printing`, `parsing`, the areas, and `rewriting`.

Code in these targets is written in verifiable style from the first line:

- plain monomorphic functions, so the code that runs is the code that is
  verified, never a rewritten model;
- no outside crates in verified paths;
- simple loops;
- safe Rust; `unsafe` only with measured justification, specified Anneal-style;
- one pinned Lean and Mathlib version, shared by code proofs and answer
  certificates.


**Aeneas rules learned while building (2026-12-17):** no early exit (`?`, `return`,
`break`, `continue`) from an inner loop — move inner loops into single-loop helpers;
at most one loop with `?` per function, and don't mix error-converting and
non-converting `?` in one loop (put `run.check()` inside the step helper); no local or
parameter named like a module (`error`, `rounding`) — it shadows the Lean namespace;
`Cow` deref counts as a nested borrow (`.into_owned()`); `Vec::pop`, `truncate`,
`unsigned_abs`, `Ordering::reverse`/`is_lt`, and comparing `Ordering`s with `==` become
opaque axioms — use `resize`, explicit matches, and plain arithmetic. Fast paths that
are not themselves verified (Kronecker multiplication, Karatsuba) keep a verified
reference (`multiply_schoolbook`) and are checked against it by property tests.

The multivariate polynomial model covers canonical sparse terms, monomial
comparison and arithmetic, and the integer and rational merge, sequential
product, and ordered division routines. The executable `multiply_schoolbook`
reference adds sorted rows. Rust tests compare the native products, including
packed chunked multiplication above the parallel threshold, with this reference.
The packed sorting and heap paths remain native; separate tests compare them
with the unpacked path. Internal modular search arithmetic and the
exact-quotient heap used in GCD searches are outside these roots. The contracts
in `Verin.Verified.Poly.Multivariate` interpret sparse terms as Mathlib
`MvPolynomial`s. The partial correctness proofs cover monomial comparison
(all three orders), product, divisibility, exact **monomial** division
(`monomialDivide`), the zero vector and accessors. Over both integers and
rationals they also cover addition, subtraction, scaling by a term, schoolbook
multiplication and list division. No readiness or workspace premise is needed
for these claims: they describe successful results, not whether a call succeeds.
For example, a returning multiword division supplies the bounds for its own
normalization buffers. Replaying its quotient steps without checkpoints gives
the same result, even if the run was not known to be ready.

Both extracted `divide_by_list` loops produce a `DivisionTrace` on success.
They select the first applicable divisor (including coefficient divisibility
over the integers), return canonical quotients and a fully reduced remainder,
and satisfy the multiply-back identity. For **polynomial** `divide_exact`, a
returned quotient multiplies back and `NotDivisible` certifies nondivisibility:
a nonzero multiple would have a reducible leading term. With valid same-ring
inputs and a nonzero divisor, the only other returned errors are interruption
and exponent overflow, including overflow in an intermediate row.

Separate success theorems in `MonomialSuccess`, `MergeSuccess` and
`ProductSuccess` give sufficient bounds. Comparison permits up to 2^32
variables so total degrees fit in 64 bits. Monomial products require each
exponent sum to fit in 32 bits. Sparse operations budget term counts and
coefficient limbs and require a ready run where applicable. Schoolbook
multiplication budgets all pairs of terms and one extra limb per row addition.
These success guarantees do not extend to polynomial division.

The model links Verin's integers, rationals, errors, and checkpoints to the
existing arithmetic model. Its remaining library glue is definitional:
`mem::take` uses the default and returns the old value, `Option::cloned` clones
the present value, `slice::first` and `slice::from_ref` are list head and
singleton, and `Vec::remove` and `Vec::default` erase an indexed element and
construct an empty vector. These add no axioms. Runtime limits and clocks
remain abstracted: `Run` is the execution context, `Run::check` can interrupt
arithmetic, and `Duration` is carried by the deadline error. These are existing
opaque declarations in the arithmetic model, not new polynomial axioms.

### Expression translation (as built)

`verin-lean::translation` lowers a small tree to Lean value and proposition
ASTs. An expression side carries its ordinary value and its separate domain
obligations. The checking adapter reads handles, declared symbol sorts and
intrinsic sign facts, attests the exact atom payloads, and builds ordered,
balanced child sequences. The core does not read the workspace, encode
numbers, select binder names, or build proof scripts. It emits a pole check
for each log and tangent and the appropriate condition for each principal
power. It refuses partial operands in guards rather than letting Lean's
arithmetic totalization change a proposition's meaning.

`just extract-lean-translation --check` checks the extract used by
`Verin.Verified.Translation`. The [preservation proof](../../lean/Verin/Verified/Translation/Preservation.lean)
shows that the extracted core returns on every finite input. The
[liveness proof](../../lean/Verin/Verified/Translation/Liveness.lean)
shows that it accepts every expression when the operands in its guards
emit no domain obligations, including when there are no guards. Under the
[adapter contract](../../lean/Verin/Verified/Translation/Semantics.lean),
successful translation produces well-typed obligations whose conjunction
is equivalent to the source domain, including guards. On that domain the
value agrees, so the two partial denotations are equal. This theorem covers
the core, not the adapter that supplies the facts or the AST printer.
Certificate-specific goal and
tactic assembly remain in `verin-checking`.

The small printer is trusted separately. It needs exact signed decimal
numerals (a nonzero denominator for a rational), safe single-token Lean
names with collision-free scope and a reserved `verin_` prefix, and the
fixed Mathlib notation and `ComplexOrder` context of replay. Parentheses
preserve AST boundaries; associative groups print as the same ordered chain
regardless of tree balance. The printer must not capture a source variable
in a membership binder. In the Lean-build tier, generated value and
proposition ASTs elaborate to independently written reference terms.

## Tests (2026-12-16)

- Each crate's tests live in that crate, under `crates/<name>/tests/`, and use
  only its public interface (tests are contracts on public behavior; internals
  are free to change).
- One test binary per crate: a single entry file whose modules mirror the
  crate's `src/` tree. Many small test binaries make linking the slowest part
  of a test run.
- A top-level `tests/` holds only what tests the whole system: the Python
  suite, cross-binding reachability, the corpus, and end-to-end checks. A
  top-level test crate depending on everything would rebuild on every change.
- Property tests run in their own tier.

### Test timing (approved 2026-12-17)

- Every regularly run test stays under 1 ms, enforced by the runner: a
  regular-tier test whose median over a few repeats exceeds 1 ms fails unless
  it is moved to a slower tier. Only tests over budget on the first run are
  repeated. A miss is contention, not failure, when the test was within budget
  at its baseline and its instruction count has not grown: a loaded machine
  slows sub-millisecond tests without changing their work. The wall budget
  is a secondary check on quiet measurements, not a failure when calibration
  shows contention in the test's own worker (including its repeat workers)
  or across the run. An instruction regression remains independent of this
  wall-time decision.
- Each test knows its typical cost: wall time on this machine, and hardware
  instruction count where the platform exposes counters. Baselines are
  recorded automatically (new tests on their first runs) and updated as a
  rolling median on main, so intentional changes are absorbed.
- The runner tells contention from regression: if time rose but instructions
  did not, or many unrelated tests slowed by a similar factor at once, the run
  is reported as contended (with the estimated slowdown) and nothing fails for
  speed. If a test's instructions rose, or it slowed alone, it is a
  regression in that test.
- A small fixed calibration workload runs at the start, end, and periodically
  on each worker, giving the current machine speed; time limits are judged
  against it.
- Each test also knows its typical memory: peak engine-accounted bytes (the
  same accounting `memory_limit_engine` uses) and allocation count and bytes
  from a counting allocator in test builds, per thread. Both are deterministic,
  so contention cannot distort them: growth beyond a small tolerance is a
  regression in that test. Regular-tier tests also have a memory ceiling.
- Each test runs in its own workspace; when it ends, the workspace must return
  every byte it accounted for, so leaks fail the test that caused them. The
  whole run also compares process memory at start and end.
- Every run prints the slowest tests, the largest memory users, and the
  contention estimate. This needs
  our own test runner (a dev-only crate), since the standard harness records
  none of this.

### Test runner as built (2026-12-17)

`just test` (regular tier), `just test-slow`, `just test-changed [base]`. Tests opt
into measurement with `verin_test_support::start()`; `#[ignore = "slow: why"]`
puts a test in the slow tier. Instruction counts and per-thread allocation
counts work on Apple Silicon; Linux gets wall time until perf counters are added.
Baselines are machine-specific and live in the shared git directory (a window
of 9 samples; only `main` moves existing samples; a branch can fill missing
metrics when a test gains a guard; `--baselines-file PATH` points a run at a
copy for experiments). The dev-only `test-counters` crate is an audited
exception to the no-unsafe rule (counting allocator, one `proc_pid_rusage`
call, and reading the executable's pages). The other exception is the
macOS `proc_pidinfo` call in `execution`, for current resident memory. Provisional defaults: regressions
are flagged but do not fail until baselines settle (`--fail-on-regression`
opts in); instruction tolerance 10% plus 50,000; 16 MiB ceiling for heap and
engine memory; doc tests are not run (tests live in `tests/`). Edit-to-test
for the whole workspace is 0.5 s today.

How instruction counts are kept trustworthy (2026-12-17, after false flags of
+10% to +130% in untouched tests). The count is the whole process's, kernel
work included, so the runner controls what else lands in a test's region:

- **The executable's pages are loaded before the first measured test.** The
  first `start()` in a process reads every page of the executable. On macOS
  the first process to run a freshly linked binary has each page checked
  against the code signature in the kernel as it is first touched (about
  100,000 instructions per 16 KiB page). Before this, the first test after
  every build paid about 2 million extra instructions (printing's first test:
  3.5 million on a fresh binary, 1.6 million on the next run), and baseline
  windows mixed cold and warm samples.
- **The regular tier runs one process per binary, without name filters**, so
  every test runs after the same tests every time, and one-time costs (a test
  support's lazily built registry: about 1.5 million instructions in algebra)
  always land on the same test. Chunks of 64 moved them whenever tests were
  added, and repeats, each a fresh process, always paid them. The slow tier
  still needs name filters, so it runs in chunks, each warmed up by the test
  just before it (run first, not reported). Repeats are warmed up the same way.
- **Instructions and memory come from the first pass**, where every baseline
  sample was taken. Repeats over budget only set wall time.
- **A flagged instruction increase is rerun before it is reported.** The
  binary runs twice more, and each test is judged on its cheapest count, since
  kernel work (page faults under memory pressure, preemption, the threads of a
  multi-threaded test) only ever adds. A real increase is deterministic and
  stays. The run's notes say how many were rerun and how many held.
- **Baselines summarize each metric by how reproducible it is**: the latest
  sample for memory metrics (exactly reproducible), the median of the latest 3
  for instructions (a few percent of noise), and the median of all 9 for wall
  time. A longer instruction window retained outdated samples after
  measurements had settled at their new baseline.
- **Guard regular tests where possible.** Foundation tests that
  predate measurement still use the wall budget on quiet runs. Their wall
  time is read from the harness's output and is too noisy for "slowed alone"
  findings. An overrun during measured worker or run contention is reported
  as explained, not as a failure. Use the slow tier for regular tests that
  genuinely exceed 1 ms when the worker is quiet.

Evidence (unchanged tree, binaries relinked between most runs): before, 6 runs after seeding flagged 6 to 53 tests each (1 to
9 instruction increases of +12% to +76%, the rest "slowed alone" on unmeasured
tests); after, 7 runs in a row flagged nothing, at calibration up to 1.9x
(one increase was rerun and dropped). An injected loop of about 60,000
instructions (+23%) in one kernel test was flagged in both of two runs, one of
them 1.6x contended.

### Benchmarks as built (2026-12-17)

`just bench` runs the real workloads in a release build and judges them like
tests. Why this shape: the project rule (real workloads from the first landing,
in instruction counts, against stored reference numbers, regressions caught like
test failures) and the measurement rules (instructions first, CAS work only,
paired A/B, an A/A noise floor, references never rerun, disk cache off).

- **Definitions are data** under `benchmarks/` at the repository root, format
  version 1: `workloads/*.json` (one file per source group; each workload has
  the corpus id, a title, its source pointer with revision, license, and
  redistributable flag, the program's name, translation notes, the expected
  result, and stored reference numbers), `references.json` (each reference run
  once: system, version, commit, date, harness floor, whether the machine was
  quiet), and `blocked.json` (every corpus item not yet translatable, with the
  first missing area it needs and its stored numbers, so an area's landing
  shows what to add). Non-redistributable sources are referenced by pointer
  only; programs are our own code.
- **Programs are Rust** against the `verin` crate (`crates/benchmarks/src/programs/`),
  keyed by the same id; every run checks one program per definition. The
  rest of the harness (definitions, runner, measurement, comparison) is the
  engine-free `verin-benchmark-harness`, so an engine edit rebuilds only the
  programs and the command, not the harness or its tests.
  Rust was chosen over Python as the primary language so the count is the
  engine's work with no binding in it, and so the harness can reuse the test
  runner's code; the format's `program.language` leaves room for Python
  workloads, which would add the binding to the region. Rejected: a call
  sequence interpreted from data (a second, slower call path) and Python first
  (binding overhead and a second counting implementation in Python).
- **One measured region per run.** A program does its setup, wraps the CAS work
  in `session.measure(|| ...)`, and returns the result as text, checked against
  the stored expectation on every run (exact text, or length and FNV-1a hash for
  long results). Each run gets a fresh workspace, so nothing interned earlier
  makes it cheaper; no result cache is attached and children run with
  `VERIN_CACHE=off`.
- **Counting reuses the test runner.** `verin-test-counters` (the audited test-only
  crate, now also reporting cycles, for an instructions-per-cycle column) gives
  the counts; the empty region's cost (about 5,740 instructions on macOS) is
  measured per process and subtracted. The harness does not link
  `verin-test-support`, whose counting allocator would add instructions to every
  engine allocation, so allocation counts are not reported; engine-accounted
  peak bytes are.
- **Child processes:** the runner starts `--rounds` processes (default 3) that
  each run every selected workload `--repeats` times (default 9) after a warm-up
  run; the median over all samples is the result, and the spread of the
  per-process medians is shown.
- **Judging:** per-machine baselines in `<git-common-dir>/verin-benchmark-baselines/`
  (rolling median of 9 on `main`, new workloads only elsewhere), classified with
  the test runner's `classify_test` and contention estimate (calibration loop
  before and after). An instruction increase over 5% plus 300 instructions fails,
  as does a wrong result or an error; wall time is calibrated, shown only when
  the machine is quiet, and never fails while instructions are flat. Reference
  columns divide Verin's count by each stored reference net of its harness floor.
- **Results:** a dated JSON per run in `<git-common-dir>/verin-benchmark-results/<machine>/`
  (`--result PATH` for a copy), never committed.
- **Paired A/B:** `just bench --compare COMMIT` exports COMMIT with `git archive`
  under `target/benchmarks/compare/`, copies this checkout's harness crates over
  it (so only the engine differs), builds it, and alternates processes of the two
  builds (A B, B A, ...). A change is called only beyond the larger of the run's
  process spread, 2%, and 300 instructions: the A/A floor measured in
  `docs/measurements/2026-12-17-first-benchmarks.md`.
