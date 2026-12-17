# C API call overhead (2026-12-17)

Retired instructions per call (macOS, Apple M2, `proc_pid_rusage`), release
build, median of 15 rounds of 20,000 calls after a warm-up, disk cache off.
`cargo run --release -p cedar-c --example call_overhead` at `c-bindings`
(branch from main `fd88121`). The C functions are called from Rust through
their `extern "C"` symbols; a C caller adds only its own call instruction.
Two runs gave the same numbers to within 3 instructions.

| Operation | Rust, `ctx` held | Rust, scope per call | C typed | C generic | C typed − Rust |
|---|---:|---:|---:|---:|---:|
| `add(x, y)` | 380 | 400 | 656 | | +276 |
| `expand(x·(y + 1))` | 22,722 | 22,751 | 22,999 | 25,440 | +276 |
| `to_text(x·(y + 1))`, text freed | 4,587 | 4,607 | 5,302 | | +715 |

- **The boundary costs about 275 instructions per typed call:** the context's
  lock (`Mutex::try_lock`), the running and cancelled flags, entering the
  workspace's call scope (`workspace.run`, 20 of the 275), catching panics
  (two thread-local accesses, each a function call on macOS), clearing the
  last error, the cached `Run`, and writing the result. Text results add a
  copy into a Cedar-allocated buffer and its free (+440 for this 9-byte text).
- **The generic entry point costs about 2,400 more than the typed function**
  for a one-argument call, counting the program making and freeing the argument
  and result values (three allocations): two name lookups (the description
  table and the declared signature, both hash maps keyed by name), the
  operation's identifier by name, checking and copying the arguments, and the
  result value. Cheap enough for wrappers of whole operations; a wrapper that
  calls in a tight loop should use the typed functions.
- Not tried yet: one combined lookup table by name for the generic path
  (description, signature, and identifier), and a lock-free context (the
  in-use check as a compare-and-swap on the running flag, which already
  exists for cancellation). Combining the two thread-local accesses in
  `panics::catch` into one measured 40 instructions *slower* (the body no
  longer inlined), so it was not kept.
