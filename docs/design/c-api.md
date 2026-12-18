# The C API

**Proposed** (2026-12-17, as built in `crates/c`). Follows the approved
[Rust and C surface](architecture.md#rust-and-c-surface-approved-2026-12-16):
one mechanical mapping from the declarations, errors as values, 64-bit
handles that are never freed, panics that never cross the boundary, and a
generic `cedar_operation_call`. Every name and convention below that the
approved pages do not already fix is a proposal, listed in
[open questions](open-questions.md#c-api-2026-12-17). Nothing is promised
stable yet; the ABI has a version from the first release.

## Shape

- **One header,** `crates/c/include/cedar.h`: the hand-written core
  (`crates/generate/src/c/core.h`), then an `#include` of one generated
  header per area (`cedar/<area>.h`), like the Rust and Python layers, so a
  new operation rewrites only its area's files. Every generated file starts
  with a do-not-edit line, and `just generate --check` covers them all. The
  header compiles as C11 and C++17 (`extern "C"` blocks); C++ will wrap it.
- **One library,** `libcedar_c.dylib`/`.so`/`.dll`, built by the thin
  `cedar-c-library` crate from `cedar-c` (an `rlib`, which the Rust tests
  call directly; keeping the shared library out of it spares every test
  build its link). Every typed function calls the public Rust API
  (`cedar`), so C, Python, and Rust share one implementation.
- **Prefix `cedar_`** for functions and types, `CEDAR_` for constants.
- **No structs except options.** Handles are `uint64_t`, objects are opaque
  pointers, and the only structs are the options structs the approved design
  calls for (below), each starting with its own size.

## Objects and ownership

| C type | What | Freed by |
|---|---|---|
| `cedar_expression` (`uint64_t`) | an expression handle: workspace, generation, node | never: lives as long as its workspace |
| `cedar_workspace*` | every expression a session builds | `cedar_workspace_free` |
| `cedar_context*` | one thread's way into a workspace: settings (limits), cancellation, last error | `cedar_context_free` |
| `const cedar_error*` | the last error of a context | owned by the context: valid until its next call |
| `cedar_value*` | an owned value: list, mapping, certificate, optional, text, integer, ... | `cedar_value_free` |
| `char*` text, `uint8_t*` bytes | results | `cedar_text_free`, `cedar_bytes_free` |

- **Expressions are handles, as approved:** equal handles are equal
  expressions (nodes are interned), `0` (`CEDAR_NO_EXPRESSION`) is never valid
  (no workspace has identifier 0) and means "absent", and a handle from
  another workspace or from a freed one is refused (`WorkspaceMismatch`,
  `StaleExpression`), never undefined behavior.
- **A workspace is shared by its contexts** (an `Arc` inside): it lives until
  the program has freed it and every context on it. Freeing it while a
  context still uses it is safe.
- **Reference counting is not exposed.** Nothing the program holds needs
  `retain`/`release`: handles are values, and every other object has exactly
  one owner (the program, or the context for errors).
- **Free functions accept NULL,** like `free`.
- `cedar_live_objects()` counts what the program holds and has not freed
  (workspaces, contexts, values, text, bytes), so a program or test can check
  it freed everything; the C test asserts 0 at its end.

**Why a context object** (a deviation from the approved line "only workspaces
and lazy computations being stepped need closing"): the approved Rust shape
is a call scope, `workspace.run(options, |ctx| ...)`, and a C function cannot
take a closure. A `cedar_context` is that scope made explicit: the settings
for its calls (as a Python settings scope), the cancellation flag another
thread sets, the cached `Run`, and the last error. Rejected alternatives:
per-thread hidden state keyed by workspace (`errno` style), which breaks for
hosts whose calls move between threads (Go's goroutines, async runtimes) and
hides settings; and passing the workspace plus a settings object to every
call, which needs a third object anyway for errors and cancellation.

## Threads

- A context is used by **one thread at a time** (the approved "one `ctx` per
  thread"). A second thread calling into a context that is busy gets
  `CEDAR_USAGE_ERROR` instead of a race: each call holds the context's lock
  (`try_lock`, never waiting).
- Workspaces are shared: open one context per thread on the same workspace.
- `cedar_context_cancel(ctx)` is the one function another thread (or a
  signal handler: it only does atomic operations) may call. It cancels the
  call running on that context, which returns `CEDAR_LIMIT_REACHED` with kind
  `CEDAR_ERROR_CANCELLED`; with no call running it does nothing and returns
  false, so a late cancel never stops the next call (as Python's Ctrl-C).

## Errors

Every function that can fail returns a `cedar_status`: `CEDAR_OK` (0) or the
error's **category**, one per branch of the [error tree](errors.md):
`CEDAR_MATHEMATICAL_ERROR` (1), `CEDAR_NOT_FOUND` (2), `CEDAR_LIMIT_REACHED`
(3), `CEDAR_EVIDENCE_ERROR` (4), `CEDAR_USAGE_ERROR` (5),
`CEDAR_INTERNAL_ERROR` (6). Programs that only need "did it work, and what
sort of failure" read the status alone.

The details are in the context's **error object**, `cedar_context_error(ctx)`,
until the next call on that context (NULL after a success):

- `cedar_error_kind`: the leaf, numbered so that `kind / 100` is the category
  (`CEDAR_ERROR_UNDEFINED` 101, ..., `CEDAR_ERROR_CANCELLED` 303, ...,
  `CEDAR_ERROR_UNKNOWN_NAME` 507, `CEDAR_ERROR_CLAIM_REFUTED` 601), and
  `cedar_error_kind_name` (the Python class name: `"Undefined"`);
- `cedar_error_message`: what went wrong and what to do next (every error
  says what to do next, as approved);
- the structured data each kind carries: `cedar_error_name` (UnknownName,
  NameConflict), `cedar_error_parameter` (InvalidArgument), the "did you mean"
  suggestions (`cedar_error_suggestion_count`, `cedar_error_suggestion`),
  `cedar_error_condition` (Undefined), `cedar_error_claim` and
  `cedar_error_counterexample` (ClaimRefuted).

Numbers are part of the ABI: never renumbered, only added. Functions without
a context (creating a workspace or context, value constructors) return a
status only. A NULL or busy context is `CEDAR_USAGE_ERROR` with no error
object, since there is nowhere to put one.

**Panics never cross the boundary:** every exported function runs its body
under `catch_unwind`; a panic (a bug in Cedar) becomes `CEDAR_INTERNAL_ERROR`
with the panic's message and location, and the panic hook keeps the message
instead of printing it (as in Python). Within the documented contract, nothing
a program passes crashes it through Cedar: NULL pointers, invalid UTF-8,
wrong handles, and unknown choice numbers all return `CEDAR_USAGE_ERROR`.
Outputs are cleared on entry, so a failed call never leaves a stale result.

## Strings

- **In:** a pointer and a byte length (`name, name_length`), UTF-8, checked.
  `CEDAR_NUL_TERMINATED` (`SIZE_MAX`) as the length means NUL-terminated, for
  C string literals. NULL with length 0 is the empty string.
- **Out, owned:** Cedar allocates, NUL-terminates, and writes the byte length
  to an optional `size_t*`; the program frees with `cedar_text_free`. Text
  may then hold NUL bytes and still be read whole by length.
- **Out, borrowed:** only error text (owned by the context until its next
  call) and static strings (versions, kind names, declared names and type
  spellings), each documented as such.

Rejected: caller-provided buffers (`snprintf` style), which print twice
whenever the buffer is too small, and a context-owned scratch string, which
the next call overwrites behind the program's back.

## Typed functions (generated)

For each declared operation `name` (dots become underscores):

```c
cedar_status cedar_name(cedar_context* ctx, <required arguments>,
                        const cedar_name_options* options, <result outputs>);
cedar_status cedar_name_lazy(...);   /* operations with a lazy form */
typedef struct cedar_name_options { size_t size; <options>; } cedar_name_options;
void cedar_name_options_init(cedar_name_options* options);
```

| Declared | C argument | C result |
|---|---|---|
| expression, condition | `cedar_expression` | `cedar_expression*` |
| integer | `int64_t` | `cedar_expression*`: an integer expression, exact |
| bool | `bool` | `bool*` |
| truth | `cedar_truth` (`CEDAR_FALSE`, `CEDAR_TRUE`, `CEDAR_UNKNOWN`) | `cedar_truth*` |
| text | `const char*` and `size_t` length | `char**` and `size_t*` |
| choice | `cedar_name_param` (`int32_t`): constants numbered from 1 | not allowed |
| optional expression or condition | `cedar_expression`, `CEDAR_NO_EXPRESSION` when absent | the same |
| optional text, optional choice | NULL text; choice `..._ABSENT` (0) | a value |
| list, mapping, certificate, other optionals | `const cedar_value*` (NULL when optional and absent) | `cedar_value**` |
| nothing | | no output |

- **Options structs, as approved, with init functions;** NULL options means
  every default. Each struct starts with `size_t size`, set by its init
  function, and Cedar reads only the fields that size covers: a program built
  against an older header passes a shorter struct and its missing options
  keep their defaults. That is what lets an operation gain an option without
  changing a published signature ("published C functions never change
  signature"), and why every operation has an options struct even when it has
  no options yet (as in Rust).
- **Integer arguments are `int64_t`:** every declared integer parameter today
  is an index, count, or order. A larger one goes through the generic entry
  point (an integer value of any size). **Integer results are integer
  expressions,** so they are exact at any size; `cedar_integer_to_int64`
  reads one that fits.
- **Choices are numbered constants** (`CEDAR_TO_TEXT_FORM_LATEX`), numbered
  from 1 in declaration order, with 0 meaning absent. A number that is not a
  choice is `InvalidArgument` naming the constants.
- Parameter names C or C++ reserves get `_value` appended
  (`default` becomes `default_value`); everything else is the declared name.
- Generation rejects an operation whose C names would collide with the
  hand-written core (found by scanning `core.h`) or with another operation's,
  as it does for Rust type names. It caught `operation_count`, a declared
  operation, against the description functions, which were then named
  `cedar_declared_operation_*`.

## The hand-written core

Versions (`cedar_abi_version` against `CEDAR_ABI_VERSION`, `cedar_version`),
workspaces and contexts, limits (`cedar_context_set_time_limit` in seconds,
`cedar_context_set_memory_limit`, `cedar_context_set_memory_limit_engine` in
bytes; 0 removes a limit), cancellation, the process-wide
`cedar_use_cache(bool)` (Python's `use_cache`), errors, and:

- **Making expressions:** `cedar_symbol` (with `cedar_symbol_options`:
  `domain`), `cedar_integer`, `cedar_integer_from_text` (any size),
  `cedar_rational`, `cedar_integer_to_int64`, and `cedar_construct` (a
  registered function by name, through construction: `sin(0)` is `0`).
  Parsing and printing are the declared operations `cedar_parse` and
  `cedar_to_text`.
- **The operator set** every binding offers: `cedar_add`, `cedar_subtract`,
  `cedar_multiply`, `cedar_divide`, `cedar_power`, `cedar_negate`, defined as
  in Python (`a - b` is `a + (-1)·b`, `a / b` is `a · b^-1`).
- **Values:** constructors per kind (`cedar_value_new_expression`, `_bool`,
  `_truth`, `_integer`, `_integer_from_text`, `_text`, `_nothing`, `_list`
  copying its items), readers that refuse another kind
  (`cedar_value_expression`, ...), `cedar_value_list_item` borrowed from its
  list, and `cedar_value_free`.
- **Serialized values:** `cedar_value_serialize` and `cedar_value_deserialize`,
  the `VALU` format (version 1) of [formats](formats.md): the shared 16-byte
  header, then a value body (expression table, then one value). Expressions
  go by structure and names, so the bytes mean the same in every workspace
  and process, and the same value always gives the same bytes.

## The generic entry point

`cedar_operation_call(ctx, name, name_length, arguments, count, &result)`:
arguments as `cedar_value*` in declaration order; options left off the end
take their declared defaults; each argument is checked against its declared
type (an integer is accepted for an expression, an integer expression for an
integer, choices are checked by exact name); an undeclared name is
`UnknownName` with suggestions. The result is a value.

To wrap Cedar from another language without a per-operation binding, the
declarations are described at run time: `cedar_declared_operation_count`,
`_name`, `_result_type`, `_parameter_count`, `_parameter_name`,
`_parameter_type`, and `_parameter_default` (a value). Types are spelled
`expression`, `list[expression]`, `mapping[expression, expression]`,
`optional[choice[pretty, latex, code]]`.

## Safety inside the library

`unsafe` appears only in `crates/c`, which does not inherit the workspace's
`unsafe_code = "forbid"`: the crate denies it and allows it only in `raw` (every
read and write through a caller's pointer), `calls` (the result shapes every
export shares), and the modules of exported functions, whose
`#[unsafe(no_mangle)]` needs it. Every `unsafe` block has a `SAFETY:` comment
(`clippy::undocumented_unsafe_blocks` is denied); each exported function's
block rests on the one contract stated at the top of the header. Options
fields are read unaligned and only within their struct's `size`; a C `bool`
field is read as a byte.

## Overhead

About 275 instructions per typed call over the direct Rust API (`cedar_add`:
656 against 380), and about 2,400 more for the generic entry point with its
values; see [the measurement](../measurements/2026-12-17-c-call-overhead.md).

## Tests

- Rust tests call the exported functions exactly as C does
  (`crates/c/tests/c/`, one module per source module): handles, errors and
  their data, limits, cancellation from another thread (slow tier), panics
  as `InternalError`, a busy context, options structs (including a shorter
  one), choices, lazy forms, values, serialized values across workspaces,
  the generic entry point and the descriptions, and a leak check (a full
  sequence twice: the second returns every byte).
- A C program (`tests/c/program.c`) compiled with `cc -std=c11 -Wall -Wextra
  -Werror -pedantic` against the header and linked to the library, run by a
  slow-tier Rust test the gate runs explicitly (requires `cc`). It
  exercises create, parse, operate, print, options, errors, the generic entry
  point, serialization, and freeing, and checks `cedar_live_objects() == 0`.
- The gate compares the public header with the linked library's exported
  symbols using `nm`, and compiles and runs the session contract below. These
  tests run serially, outside the sub-millisecond test tier.
- Generator tests check the C output's shapes, the per-area split, reserved
  words, and name collisions.

## Session services (2026-12-18)

**Public today.** The three limit setters keep their signatures. Their header
and implementations now come from `crates/declarations/src/session.rs`, as
do the Python settings constructor and the shared immutable settings overlay.
`cedar_assume` already implements the [scoped rebuild](construction-and-conditions.md#assumptions-approved-2026-12-16):
only the result carries the guard, never the context. The compiled C test
checks both the rewritten result and the unchanged next calculation.

**Implemented, pending C signature approval.** No new symbols in the installed
library or header. `just generate` emits private declarations and wrappers under
`crates/c/tests/session/generated/`; only the contract-test library includes
them. The gate builds that library from the same binding modules and runs
`crates/c/tests/session/program.c` against it. The internal `cedar-session`
crate uses the existing native APIs, not a second math dispatch table.

- Restart takes a nonblocking exclusive lock on the shared generation; a
  running call or paused worker prevents it. Idle contexts stay usable, but
  old handles, recordings and continuations cannot cross the restart. Refuse
  generation wrap instead of making the oldest handles live again.
- All nine settings are scoped to the context. Digits and bits set the same
  precision; the same choices and conversions serve Python. As before, zero
  removes a C limit. Invalid settings leave the old scope intact.
- A context can step one pending expression at a time. A worker pauses at
  each recorded operation or construction until the next request. Completion,
  explicit close or freeing the context joins it. Evaluation uses `Ctx::force`;
  already computed values need not yield any steps.
- A limit on a dispatched operation retains its invocation, not caller
  pointers. Expression results also supply a pending handle on the error.
  Retry uses a fresh run and the original result settings. The journal keeps
  earlier steps; as in Rust, the cache may resume a checkpoint, otherwise the
  interrupted operation runs again. This is not a saved native call stack.
- One-level inspection reads `NodeView` without forcing: a function or
  application head, child handles and exact atom data. Records are owned
  values of named pairs. List items are borrowed. Steps include inputs and
  outputs, rule or construction conditions, citations and any certificate.
  Certificate fields are the registered kind/version, claim, payload and
  citations. Reading a certificate grants no evidence; a requested minimum
  goes through the existing checkers.
- Saving uses explicit labels and atomic replacement in the shared `WORK`
  format. Load into a new context on a fresh workspace for isolation or
  explicitly reuse the destination for a merge with conflict checking.

Cache status and constructing decorated symbols from C remain separate work.
