# Settings, workspaces, and the cache

Approved 2026-12-16.

## Settings

- Settings exist only as scopes; there is no global settings layer (marimo
  tracks variables, not mutations, so a global change would leave dependent
  cells stale).
- Settings objects are immutable values: `precise = settings(digits=50)`, then
  `with precise:`.
- Contents: `digits` or `bits`, `rounding`, `time_limit`, `memory_limit`,
  `memory_limit_engine`, `threads`, `recording`, `minimum_evidence`.
- Never in settings: assumptions, printing, dialect, seeds, cache control,
  `hold`.
- Arguments are the default; settings are for what arguments can't reach.

## Limits

- `memory_limit` limits the whole process, sampled at the points where
  cancellation is checked.
- `memory_limit_engine` limits memory the engine allocates and tracks itself.
- Hitting a limit raises an error that says which limit was hit and what was
  measured, and carries the computation for resuming (see [errors](errors.md)).

## Workspaces

A `Workspace` holds everything a session builds: interned expressions, symbol
definitions, and the current generation.

- Python has one default workspace per process; most users never see it.
- `with Workspace():` creates an isolated one, for servers and tests.
  Combining values from two workspaces raises `WorkspaceMismatch`.
- The workspace owns the disk cache.

**As built in Python (2026-12-17):** `settings(...)` returns an immutable `Settings`
value; entering it merges the named settings into the enclosing ones. Scopes (settings and
workspaces) are stacks in `contextvars`, so each thread and asyncio task has its own; until
the first scope is entered anywhere, calls skip the lookup. Every Python value holds its
workspace (and keeps it alive), and each call runs in its operands' workspace; the current
workspace only matters for values made from nothing (`Symbol`, `Integer`, parsing).
Symbol-free values are copied between workspaces, so `Symbol("t", domain=PositiveReals)`
works inside `with Workspace():`; symbols from another workspace raise `WorkspaceMismatch`.
Ctrl-C: a watcher thread reads Python's signal wakeup descriptor and cancels the main
thread's released engine call, which raises `Cancelled` (also a `KeyboardInterrupt`);
Python's own handler still runs. Operator fast paths keep the GIL and see Ctrl-C on return.

## The disk cache

- **On by default,** in the platform cache folder (`~/Library/Caches/cedar`,
  `~/.cache/cedar`, `%LOCALAPPDATA%\cedar`, browser storage for WebAssembly).
- SQLite, data only, with a 1 GB default cap and least-recently-used eviction.
- **Keys** are content hashes of the operation, its canonical inputs, the
  settings that affect the result, and the engine build. An upgrade never
  serves a stale answer.
- **Saved:** finished results with their steps and evidence; completed steps
  of long computations (checkpointed by elapsed time at step boundaries); and
  negative results. Definitive failures are never retried; "ran out of budget"
  is resumed with a larger budget; user cancellation records no failure.
- Randomized methods derive their seeds from the key, so resuming equals
  running straight through.
- Step state must be plain data: pure transitions, which also suits Aeneas.
- An in-memory filter makes misses nearly free; writes happen only after about
  a second of work.
- An unusable disk means running uncached; `cache_status()` explains why.
- Opt out with `use_cache(False)` or an environment variable.
- Inside a recording, an entry lacking steps is recomputed with steps kept.
- Expensive startup data (such as compiled rule decision trees) is built at
  compile time instead of cached.
- Every benchmark and timing harness runs with the cache off.

## Saving and loading

The cache makes everyday persistence automatic: rerunning a notebook is
instant. Explicit saving is for moving, sharing, and archiving work.

- `ws.save(path)` saves the caller's Cedar variables by name (and plain
  containers of them), found by inspecting the calling scope, and reports
  what it captured and skipped. `ws.save(path, label=value)` selects or
  renames.
- A save holds the values, the symbol registry, and the cache entries this
  workspace produced (`include_cache=False` leaves them out; a size cap
  applies). Other engine builds ignore the cache entries, but the values
  still load.
- `load(path)` always returns a read-only mapping: `work["F"]`,
  `work.unpack("F", "eq")` (always a tuple), `work.names`, and the engine
  version and date. It loads into a fresh workspace by default; merging into
  the current one is explicit and raises on a symbol clash.
- There is no automatic variable injection. In marimo, use
  `F, eq = load(path).unpack("F", "eq")`.
- The format is data only, so opening a file never runs code. `pickle` uses
  the same format.
