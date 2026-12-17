# Speed round 2 (2026-12-17)

Follow-up to `2026-12-17-kernel-speed.md`, `2026-12-17-binding-round-2.md`, and
`2026-12-17-recording-cost.md`. Retired instructions (macOS, Apple Silicon,
`proc_pid_rusage`), release builds, `-j 3`, paired A/B on the same machine:

- **before**: `main` at `66b8cd3` (storage, elementary functions, and rewriting
  merged), built from a clean export;
- **after**: branch `speed-2` at `1a0aa01` (the same `main` merged in).

## Python (`just/compare_call_paths.py cedar`)

Median over five processes (`PYTHONHASHSEED` 1–5, runs of the two builds
alternated) of the script's median of 15 rounds of 20,000 calls, loop included.
CPython 3.14.3; both extensions built by `just/python.py measure`.

| Call | before | after | change |
|---|---:|---:|---:|
| `pass` (loop floor) | 336 | 336 | |
| `x == y` | 896 | 896 | |
| `hash(x)` | 1,160 | 1,160 | |
| `x + y` | 2,391 | 2,195 | −8.2% |
| `x * y` | 2,393 | 2,197 | −8.2% |
| `x / x` | 7,864 | 7,686 | −2.3% |
| `2*x + 3*x` | 13,175 | 12,536 | −4.9% |
| `str(s)` | 5,097 | 5,032 | −1.3% |
| `str(big)` | 12,822 | 12,702 | −0.9% |
| `repr(big)` | 16,896 | 16,724 | −1.0% |

`x + y` was 2,162 before the class tree (binding round 2 measured 2,370; main's
storage hook added about 20 more). It is now 2,195 with the class tree kept.
`just measure-python` (loop subtracted, one process) agrees: `x + y` 2,059 →
1,859, `x + 1` 3,623 → 3,422, `_cedar.call('simplify', x)` 4,732 → 4,633,
`_cedar.call('to_text', s, None)` 7,059 → 6,949; `str(s)` 4,809 → 4,863 in that
single run, within the ±60 seen between processes (the five-process median
above has it 65 lower).

## Rust (`cargo run --release -p cedar --example call_paths`)

Median of 15 rounds of 20,000 calls (100-term rows: 200), loop subtracted; two
runs of each build, which agreed within 20 instructions.

| Call | before | after | after / before |
|---|---:|---:|---:|
| `ctx.add(x, y)`, fresh | 2,958 | 2,802 | 0.95 |
| `ctx.add(x, y)`, interned | 403 | 375 | 0.93 |
| `ctx.multiply(x, y)`, interned | 403 | 375 | 0.93 |
| `x/x`, guarded | 5,772 | 5,680 | 0.98 |
| `2x + 3x` | 6,988 | 6,822 | 0.98 |
| `content_hash(x)` | 32 | 32 | 1.00 |
| 100-term sum of new symbols, one `construct` call | 123,485 | 86,088 | 0.70 |
| 100-term sum, folded `add` (99 calls) | 1,878,392 | 1,762,469 | 0.94 |
| `x + y` through `ctx.call` (cached id) | 886 | 858 | 0.97 |
| `x + y` through `ctx.call_named` | 1,127 | 1,117 | 0.99 |
| `simplify(x)`, typed API | 468 | 467 | 1.00 |
| `simplify(x)`, `ctx.call_named` | 585 | 604 | 1.03 |

`simplify` through `call_named` goes through no changed code (registry name
lookup, then dispatch); its +19 is build layout, of the size seen between builds
of identical code.

## Recording (`recording_cost`, `crates/checking/tests/checking/cost.rs`)

Median of 7 fresh workspaces after a warm-up, 200 rounds of the construction
workload (`workload.rs`); 4,766 construction steps kept in both builds.

| Configuration | before | vs off | after | vs off |
|---|---:|---:|---:|---:|
| recording off | 81,694,016 | | 78,475,111 | |
| recording off, A/A repeat | 81,941,655 | +0.30% | 78,722,387 | +0.32% |
| `recording = true`, no recorder | 84,877,280 | +3.90% | 78,484,177 | +0.01% |
| recorder attached, `recording = false` | 81,701,056 | +0.01% | 78,490,358 | +0.02% |
| recording on (full) | 94,597,267 | +15.79% | 84,513,865 | +7.70% |

Full recording now costs 7.7% over recording off on the same build; against
before's recording off it is +3.5%. Where the remaining 6 M instructions go
(removal experiments, not kept): the recorder itself (thread-local buffer
appends) about 1.8%; capturing a step in the kernel (stripping guards,
assumed facts, the call) about 1.5%; the rest, about 4.4%, is citation
bookkeeping and rule work done only while recording, spread over the 8,520
constructions that run in full in each mode (counted: the same in both
modes, so no construction runs in full only because recording is on). The
default is not decided here.

## What each change bought

Python `x + y` unless noted, in order (each measured against the previous
build; changes of ±20 are within build-layout noise):

1. **Settings without a scope lookup** (`3a63af1`, −43). Until a scope is
   entered, `settings::current` returns the default without calling the
   non-inlined scope reader.
2. **Construction returns the node kind** (`3a63af1`, about −50). New
   `Ctx::construct_with_kind` returns `(Expr, NodeKind)`; the kind of a
   settled or kept call is known without reading the node. The binding's
   operators classify from it; `node_kind` replaces `view` for the rest.
   The settled-call lookup moved into a small inlined helper in front of the
   full construction, so `construct` itself did not slow down.
3. **Boundary bookkeeping** (`80f6e26`, `c10cdd4`, −50). Failures (errors and
   panics) are boxed, so each layer of the boundary passes a few words
   instead of an 80-byte `Error`; the run cache chooses a run and calls the
   body once (it was inlined three times); `Workspace::run` and the operand
   conversion are inlined. Catching panics alone measured about 50: almost all
   of it was moving the large result through `catch_unwind`.
4. **Call-hash prefix per function** (`2f25122`, Rust interned 397 → 370,
   Python −30). The content hasher's state after a call's tag and function
   hash is the same for every call of a function, so it is saved in the
   registry entry; `construct` reads the function entry once instead of
   twice. Hash values are unchanged (the serialization is the same).
5. **Symbol sort-key prefix** (`d633884`, 100-term one call 122,880 → 92,732;
   fresh `add` −66). Symbol nodes keep `SymbolOrder`: named or fresh, and the
   first eight bytes of the name (zero-padded, big-endian) or the high half
   of the invocation. When two prefixes differ they order the symbols as the
   full keys do (zero is the least byte and a proper prefix orders first);
   when equal, the full comparison runs as before. New test
   `symbols_compare_by_name_bytewise` covers shared prefixes, long names,
   NUL bytes, non-ASCII, decorations, and named before fresh.
6. **Node tag byte, boxed rationals, hash in two words** (`1dd80f8`; fresh
   2,853 → 2,822, `2x + 3x` −170, 100-term one call −7,000). `Node` is
   `#[repr(u8)]`: its variant is one byte load instead of a niche decode
   (the decode showed up in every comparison and construction). Rationals
   are boxed (looked up before boxing, so existing ones allocate nothing),
   and the record's hash is two `u64`s, so a node record is 152 bytes
   instead of 192.
7. **One probe to insert a new key** (`28645c5`, fresh −20). The intern
   table's vacant entry remembers whether the key was present, so a new key
   is inserted with one probe instead of two.
8. **Recording** (`0ade81a`, `1a0aa01`; full recording +15.8% → +7.7%):
   - settled calls have levels: settled (kept, required nothing), and quiet
     (also known to cite nothing, learned by a recorded construction).
     Recording skips quiet calls, so the shortcut no longer turns off
     (that alone was 3.9%);
   - the kernel reports a borrowed `ConstructionRecord` (arguments,
     conditions, and theorem names on the stack: eight theorems inline), so
     capturing a step allocates nothing in the kernel;
   - `Recording` keeps steps flat in a per-thread buffer (no lock, no
     per-step allocation; operation steps boxed) and hands the buffer over
     when the thread's `with_recorder` scope ends (the kernel calls the new
     `Recorder::flush`), when the thread records into another recording,
     when it reads this one, or when it exits.

## Tried and dropped

- **Up to two arguments inline in the node** (no allocation for a binary
  call): fresh `add` −150, but every read of a call's arguments paid a branch;
  `str(big)` +740 and `repr(big)` +1,200 from Python, `2x + 3x` +60.
- **The construct body returning "known call" without the settled-call
  split**: +20 to +60 on every full construction.

## Interface changes

- Kernel: `NodeKind` (public enum), `Ctx::node_kind`,
  `Ctx::construct_with_kind`. Names pending approval.
- Kernel: `Recorder::record_construction` takes `&ConstructionRecord<'_>`
  (new public struct, a borrowed `ConstructionStep`, with `to_step`;
  `ConstructionStep::as_record` goes the other way); new
  `Recorder::flush` with a default. `cedar-storage`'s collector was updated
  to match (its replay converts kept steps with `as_record`).
- Recording order across threads: each thread's steps stay in order, and
  arrive as one batch per thread when it hands them over (before, steps from
  different threads interleaved as they finished). Trace search does not
  depend on order across threads.
- The settled-call shortcut now also applies while recording, for quiet
  calls (`docs/design/construction-and-conditions.md` updated).

## Not done

- Fresh construction (2,802) is still mostly storing the node: the facts
  rule, boxing the arguments (a `malloc` is about 300 instructions; see the
  inline-arguments attempt above), the write lock, the arena slot (a
  `OnceLock` set), and accounting (three atomic adds).
- Python `x + y`: what remains above `x == y` is mostly allocating and freeing
  the result object (pyo3's `tp_alloc` through `PyType_GetSlot` under abi3, and
  the dealloc trampoline) and the construction itself.
