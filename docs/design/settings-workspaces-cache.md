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

**Bindings (2026-12-18):** `crates/declarations/src/session.rs` drives the Python
constructor, native overlay, and C settings adapters. See [C session services](c-api.md#session-services-2026-12-18)
for which signatures are public and how restart and save/load are tested.

Python's `workspace.restart()` starts a new generation of that workspace.
Existing scopes still refer to the same workspace; its old expressions and
pending values raise `StaleExpression`. Restart is nonblocking and refuses
while an engine call in the workspace is active. Other workspaces are not
changed.

## Limits

- `memory_limit` limits the whole process’s current resident memory (Linux and macOS), sampled at the points where
  cancellation is checked.
- `memory_limit_engine` limits memory the engine allocates and tracks itself.
- **Approved 2026-12-18:** per-call limits are `budget=` on operations, with
  time and memory only. Scope `time_limit` and `memory_limit` supply defaults;
  there is no `work_limit` setting and no shared work unit. An exhausted budget
  returns an incomplete value, not an exception; Ctrl-C still raises
  `Cancelled`. See [finding incomplete parts](evaluation-and-laziness.md#incomplete-results).
- Retrying with a larger budget resumes from the disk-cache checkpoint when
  one exists. The budget does not change the mathematical inputs to the cache.
  An explicit limit on a lazy call covers observation of its deferred operands
  as well as the outer operation. Interrupted observations are not memoized as
  final answers. The approved C `verin_resume` retries the original pending
  invocation with the context's current limits and the captured result settings.

For a time-only cap, pass `budget=timedelta(seconds=1)`. To cap both resources,
pass `budget={"time": timedelta(seconds=1), "memory": 500_000_000}`. The
shared memory cap is in process bytes; it does not replace the engine-memory
scope setting. An explicit per-call cap cannot relax an enclosing cap.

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
A call made by a callback belongs to the call that runs the callback: Ctrl-C stops both.
A Ctrl-C that Python has handled stops no later call: the main thread also reads the
descriptor, after a callback and before a call (at most every 20 µs, since a look costs
about a third of a microsecond), and whoever reads a signal acts on it under the GIL.

## The disk cache

- **On by default,** in the platform cache folder (`~/Library/Caches/verin`,
  `~/.cache/verin`, `%LOCALAPPDATA%\verin`, browser storage for WebAssembly).
- **File store (approved 2026-12-18):** one checksummed file per entry in
  sharded directories. Writers atomically rename a temporary file into
  place; access updates file modification time for least-recently-used
  eviction. The default cap is 1 GB. There is no SQLite dependency.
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

**As built (storage, 2026-12-17; proposed where it departs from the above):**

- **Hook.** `Ctx::call` consults a result cache only for operations declared
  `cacheable` (a new declaration field; `simplify` is the only one so far), and
  never inside `.assume` scopes, whose results depend on assumed facts no key
  covers. The kernel holds the hook (`ResultCache`, attached once per workspace
  with `Workspace::attach_result_cache`); `verin-storage` implements it, so the
  kernel never compiles against storage. Cost with no cache: +4 instructions per
  `ctx.call` (882 → 886, paired, release build); a cacheable operation without a
  cache attached, +10; with the cache attached but turned off, about +140; a
  miss with the cache on, about 2,000 instructions (0.2 µs); a hit about 35 µs,
  mostly system calls (`crates/storage/examples/cache_overhead.rs`).
- **Keys** are the kernel's `ctx.cache_key` (operation name, the arguments'
  content hashes, `Settings::result_key`) hashed with the engine build identity.
  A hit is also checked against the stored operation name, result settings, and
  arguments, as bytes and before the entry's expressions are read (which
  would define the symbols of another call here), so a key collision is a
  miss, never a wrong answer (see
  [Hashes and collisions](#hashes-and-collisions)).
- **Build identity:** 128 bits of SHA-256 over the entry format version, the engine version,
  the source stamp (`VERIN_SOURCE_STAMP`, compiled in: SHA-256 of every tracked
  file under `crates/`, `lean/`, `Cargo.toml`, and `Cargo.lock`, computed by
  `just/source_stamp.py`), the registry's fingerprint (declared operations,
  functions, certificate kinds, fact slots, properties), and the Lean theorem
  list. Identical sources give identical identities on every machine; any edit
  gives a new one. **A build without a stamp has no cache** (`cache_status()`
  says so), because an edited development build could otherwise serve answers
  from the code before the edit. `just test-python` builds are stamped; release
  wheels must be.
- **Store: files, not SQLite** (approved 2026-12-18). One file per entry,
  `entries-v5/<first key byte>/<key>.entry`, written to a temporary file and
  renamed into place. No dependency (SQLite would add a C build to a crate
  every binding links), no shared index to corrupt or lock, atomic under
  concurrent processes, and a crash leaves at most a damaged file, which its
  checksum turns into a miss. Least-recently-used eviction by file
  modification time (set from the cache's clock on write and hit) down to nine
  tenths of the cap, swept by each process after it writes a sixteenth of the
  cap. Per-shard directory listings kept in memory answer most misses without
  the file system (refreshed after ten seconds, so other processes' new
  entries are found soon after).
- **Stored:** finished results, including unchanged expressions and definitive
  mathematical/search errors, after at least `minimum_work` (default one second
  on the run's clock), with their steps when recorded. Limits, cancellation,
  evidence and workspace errors, and pending values are not finished results.
  A recording without cached steps recomputes; a hit replays the stored steps.
- **Fresh symbols** in disk entries and save files round-trip by invocation
  digest, local index, decorations, and domain. Loading interns that
  identity in the destination workspace, so a cached fresh symbol equals its
  recomputed counterpart without colliding with a user-named symbol. No
  workspace handles or display names are persisted as identities.
- **Checkpoints:** a cacheable algorithm may offer plain-data state at completed
  step boundaries. `simplify` does so after shrinking sweeps, keeping the
  current expression and the work units already charged. Writes are throttled
  by the same elapsed-time threshold. Checkpoints use a separate key and tag
  under the same build and input validation; they are never returned as final
  results. Repeating the call with a larger time or memory limit, even in a
  new process, continues from the last stored boundary. Recordings start from
  the original input to keep a complete trace. The checkpoint does not promise
  progress inside an interrupted sweep or carry state between different
  algorithm arguments, such as different `simplify` work budgets.
- **Controls:** `use_cache(False)` and `use_cache(True)` (which re-reads the
  environment) for the whole process; `VERIN_CACHE=off` (any value other than
  `on` or `off` is refused, and the refusal is the status); `VERIN_CACHE_DIRECTORY`
  replaces the platform folder. The environment's `off` wins over
  `use_cache(True)`, so a benchmark harness stays uncached whatever a notebook
  says. `just test-python` and `just measure-python` run with `VERIN_CACHE=off`;
  Rust tests attach no cache unless they test it, in a temporary folder.
- **Status:** `cache_status()` returns a `CacheStatus` (`state`: `"active"`,
  `"off"`, or `"unavailable"`; `directory`; `reason`; and this process's
  `hits`, `misses`, and `writes`).

## Hashes and collisions

**Decided:** a hash collision never has a wrong result as its consequence. A
hash says where to look; whether something was found is decided by comparing
contents. What has to be identified where its contents cannot be compared (in
another workspace, process, or file) is identified by a digest from a
cryptographic hash (SHA-256, `verin_execution::Sha256`, of which 128 bits are
kept).

The structural hash (`crates/kernel/src/hash.rs`) is fast, not cryptographic:
someone who looks for two expressions with one hash can find them.

| Where | After equal hashes | On a collision |
|---|---|---|
| Intern table (`store/mod.rs`) | the whole node is compared | both nodes, in one bucket |
| Symbol index, name indexes, facts of guards, all maps and sets | the whole key is compared | both entries |
| Deferred calls (`find_pending`) | operation, arguments, result settings, and stop | the second takes the next free place in the index |
| Canonical order (`ctx/order.rs`) | never uses a hash; deferred calls order by operation, arguments, settings, and stop | none |
| Flattening sums and products (`has_duplicate`) | the full rule looks for equal terms | the full rule runs in vain |
| Rule signatures (`rule_set/signature.rs`) | a filter; the rule is then matched | a rule is tried in vain |
| Sample points of numerical checks | the hash only seeds the generator | two claims are checked at the same points |
| Python `hash()` | Python asks `==`, which compares handles | both keys, in one bucket |
| C equality | compares handles; no hash | none |
| Recordings and step tables | keyed by handle or position; no hash | none |
| Disk cache entries and checkpoints (`storage/workspace.rs`) | format, build, operation, settings, arguments, and the kind of entry | a miss, before anything of the entry is read; the later entry replaces the earlier |
| Lean verdicts (`lean/cache.rs`) | the whole checked text, stored in the file | a miss |
| Checksums of entries and save files | they find damage, and decide nothing else | damage is not noticed |

One comparison still rests on a hash that is not cryptographic: the benchmark
workloads store a long expected result as its length and 64-bit FNV-1a
(`benchmark-harness/definitions.rs`), so a wrong result of the same length
with the same hash would pass there. No answer depends on it.

These stand alone, as SHA-256 over the full contents:

| Identity | Over |
|---|---|
| Fresh symbols | the operation's name and its arguments, by structure, then the local index |
| Variables of a rule stated as an equation | the same, and the placeholder's domain |
| Coordinate chart markers | the chart's structure |
| Sampled undefined functions in numerical checks | the function's structure |
| Build identity and registry fingerprint | every declared name, the source stamp, and the theorem list |
| Source stamp, Lean project identity, and Lean claim names | files, and the claim's text with its imports |

A counter would also keep fresh symbols apart, but it would name one
computation's symbols differently in another workspace, on another thread, or
when read from the disk cache. The digest is worked out when a call makes its
first fresh symbol, so other calls don't pay for it.

**Tests.** The kernel feature `short-hashes` cuts the structural hash to six
bits. `just test-short-hashes` runs the whole suite that way: almost everything
collides, and every result must stay the same. Left out there are the tests
that state hash values, or count the files of a cache. It does not reach
hashes that are not the structural one: the name indexes of the registry, the
term keys of `has_duplicate`, the heads in rule signatures, the standard maps,
and the digests.

## Saving and loading

The cache makes everyday persistence automatic: rerunning a notebook is
instant. Explicit saving is for moving, sharing, and archiving work.

- `ws.save(path)` saves the caller's Verin variables by name (and plain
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

**As built (2026-12-17; names marked proposed need approval):** the `WORK`
format ([formats](formats.md)). `ws.save(path, *, include_cache=True, **labels)`
and `save(...)` (the current workspace) find Verin variables in the calling
scope (names not starting with `_`; values that are Verin expressions or
lists, tuples, and dictionaries holding at least one, with ints, strings,
booleans, and `None` beside them) and return a `SaveReport` (proposed) with
`captured`, `skipped` (name: reason, such as "contains a float" or "belongs to
another workspace"), and the cache entries carried and left out. Explicit
labels raise instead of skipping. Pending values are computed first. The file
is written to a temporary name and renamed. The symbol registry saved is the
symbols the values use (with name, decorations, and domain); declared
functions (`Function("q1")`) are symbols whose domain is a function space, so
they are saved and loaded the same way. Cache entries
the workspace wrote or answered from go along up to 100 MB (proposed);
loading reports but never imports these entries, even from the same build.
Save-file checksums detect damage, not authorship of cached answers. `load(path, *, merge=False)` returns `SavedWork` (proposed), a
read-only `Mapping` with `names`, `unpack`, `engine_version`, `date` (UTC),
`cache_entries`, and `cache_entries_imported`; `merge=True` (proposed) loads
into the current workspace and raises `NameConflict` on a symbol defined
differently there. A workspace save includes otherwise unreferenced
published symbols, with canonical identities and domains. They are not
reported as saved labels; an explicit merge checks their definitions too.
Python pickle stores a single expression in the same
`WORK` format, without cache entries or unrelated symbols. It forces pending
values just as saving does. `pickle.loads` restores into the current
workspace so related expressions in one pickle can be used together; enter
`with Workspace():` for isolation. As with any Python pickle, load only
trusted pickles; use `load` for the data-only file interface.
