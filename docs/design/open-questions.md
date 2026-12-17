# Open questions

## Still to design

- **Kernel internals:** node layout, interning, hashing, registered fact
  slots. Technical choices, decided with measurements.
- **The Lean project's layout,** the rule-to-theorem table format, and the
  certificate encoding. Technical choices.
- **LaTeX input** for the parser.

## Names not yet approved

- The project's final name (Cedar is a placeholder).
- The declarations and generator crate names.

## Deferred decisions

- FLINT: opt-in, or on by default in published wheels; licensing and packaging
  to confirm.
- Whether recording is on by default: decided by measured cost.
- Whether conditions convert to `bool`: currently they raise; revisit with real
  users.
- What counts as a "fast" check: measured once the engine exists.
- Evidence in depth: the levels may still change.
- C ABI stability: the rule exists, but nothing is promised yet.

## Toolchain findings (2026-12-17)

- Aeneas and Charon work on this Mac (smoke test proved a lemma end to end). Cedar's
  Lean project pins `leanprover/lean4:v4.36.0` and Mathlib `v4.36.0` to match the
  Aeneas Lean backend.
- Anneal only verifies on x86_64 Linux: its MIR capture refuses other systems and
  targets, and its Lean sandbox is Linux-only. Open: where Anneal runs (an x86_64 Linux
  machine, or an emulated VM, which is untested and likely slow). Nothing needs it until
  the first unsafe fast path exists; until then the code stays free of unsafe.

## Needs the user (from core-function rules, 2026-12-17)

- ~~`0**0`~~ Decided 2026-12-17: `0**0 = 1`, following Lean (see principles).

Decided as technical (no user-facing change): `0**a = 0` for `Re(a) > 0`; the 10,000-bit
exact budget applies to each reduced numerator and denominator; `sqrt(t)` is `t**(1/2)`.
- **Names from the declarations pipeline (proposed, unapproved):** `to_text(form)` as
  the Rust/C/Python operation behind `str`, `print`, and `to_latex`; Rust traits
  `<Area>Operations` (e.g. `SimplificationOperations`), `<Operation>Options`
  (e.g. `ToTextOptions`), `<Operation><Parameter>` enums (e.g. `ToTextForm` with
  `Pretty`, `Latex`, `Code`), `LazyCalls`/`Lazy` for `ctx.lazy()`,
  `declared_operations()`; `equal_to(other)` for the second parameter; claim kind
  `equivalence` and certificate kind `rewrite_chain` for `simplify`.
- **Names from the test runner (proposed, unapproved):** crates `cedar-test-counters`,
  `cedar-test-support`, `cedar-test-runner`; `cedar_test_support::start()` returning
  `RunningTest`; `CEDAR_TEST_MEASUREMENTS`; the tier word `"slow"`; recipes
  `test`, `test-slow`, `test-changed`.
