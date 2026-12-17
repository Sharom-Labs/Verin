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

The first stage has 29 crates, each named `cedar-<name>` (names only need to
be clear and unambiguous). From the bottom:

| Layer | Crates |
|---|---|
| No expressions at all | `execution`, `arithmetic`, `polynomials` (optional FLINT backend: deferred) |
| Kernel | `kernel`, including `Ctx` and its operation dispatch table |
| Base | `core-functions`, `evidence` |
| Libraries and services | `rewriting`, `printing`, `parsing`, `storage`, `lean` |
| Plug-ins | `units` |
| Areas | `sets`, `numeric`, `algebra`, `elementary-functions`, `conditions`, `linear-algebra`, `calculus`, `simplification`, `solving`, `integration` |
| Public API | `cedar` |
| Build time | `declarations`, `generate` |
| Bindings | `python`, `c`, `webassembly`, `hints`; later `sympy`; the Lean package (not Rust) |

**Rules that keep it fast to build at millions of lines:**

- **Areas call each other through `ctx`, never directly.** Each area registers
  its operations at startup; `ctx.decide(...)`, `ctx.simplify(...)`, and the
  rest dispatch to them. An area compiles only against the base, the kernel,
  `polynomials`, and `rewriting`, so editing it rebuilds only that area, `cedar`,
  and the bindings. Areas may call each other in both directions.
- Hot small operations (add, multiply) stay direct calls. Making any other path
  direct after measuring is a local change.
- **Declarations are a build-time input only.** `generate` reads `declarations`
  and writes committed source, one file per area, rewriting only files whose
  content changed. No runtime crate depends on `declarations`.
- At startup, `cedar` checks that every declared operation has exactly one
  registered implementation, so a missing registration fails in any test run.
- **The kernel and base are frozen after the bones:** they are the only crates
  whose edits rebuild everything.
- **The top stays thin:** `cedar` and the bindings hold generated glue and the
  registry. Development builds link the engine dynamically.
- Monomorphic code (also the Aeneas rule) compiles once in its own crate. Few
  procedural macros, no code generation in `build.rs`, no feature-flag
  combinations. Large rule bases are data, compiled by a step cached on their
  content hash, never generated Rust.
- Math is tested in Rust, per crate; the Python suite tests only the binding
  surface, so a math change never builds a wheel. Gates run the changed crates
  and what depends on them.
- A crate splits by concept when its incremental build or test time crosses a
  budget. Every landing records the time from editing a leaf crate to its test
  result, and the build's critical path.
- Lanes work in separate area crates and share one build cache across
  worktrees.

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
| `e.simplify(method="trig")` | `ctx.simplify(&e, SimplifyOptions { method: Trig, ..Default::default() })?` | `cedar_simplify(ctx, e, &options, &result)` |
| `e.simplify.lazy()` | `ctx.lazy().simplify(&e, options)?` | `cedar_simplify_lazy(ctx, e, &options, &result)` |
| `x + y` | `ctx.add(&x, &y)?` | `cedar_add(ctx, x, y, &result)` |

- Everything in Rust goes through `ctx`.
- Options are plain structs with defaults; C gets init functions.
- **Errors are values.** Rust returns `Result<T, Error>`, with `Error`
  mirroring the [error tree](errors.md) and carrying structured data. C
  returns a status code and a queryable error handle. Panics are reserved for
  bugs in Cedar and become `InternalError` at the boundary; they never crash
  the host program.
- **C handles are plain 64-bit values** encoding the workspace, the node
  index, and the generation. Nothing is reference counted or freed; a handle
  from before `restart()` is rejected. Only workspaces and lazy computations
  being stepped need closing.
- Published C functions never change signature; new behavior arrives as new
  functions. A generic `cedar_operation_call` lets other languages wrap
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
- the C functions, the header, and a generic `cedar_operation_call`;
- documentation page skeletons;
- cross-binding reachability tests.

Generated output is committed with a do-not-edit header, and the gate runs
`just generate --check`. Crate names are open.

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
- FLINT: decision deferred.

## Repository (approved 2026-12-16)

Cedar lives in a fresh repository. The symrs codebase is reference only.

## Verification-friendly code

Approved 2026-12-16 (tentative choice of tools: Aeneas plus Anneal). Guidelines
drawn from experience verifying Rust with Lean:

- verified paths are plain monomorphic functions, so the code that runs is the
  code that is verified, never a rewritten model;
- no outside crates in verified paths;
- simple loops;
- safe Rust; `unsafe` only with measured justification, specified Anneal-style;
- one pinned Lean and Mathlib version, shared by code proofs and answer
  certificates.
