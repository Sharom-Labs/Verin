# Open questions

## Still to design

- **Printing and parsing:** formats, round-tripping, and readable `repr`.
- **The Rust and C API surface:** naming of `Ctx` methods, result types,
  handles.
- **Kernel internals:** node layout, interning, hashing, registered fact
  slots. Technical choices, decided with measurements.
- **The Lean project's layout,** the rule-to-theorem table format, and the
  certificate encoding. Technical choices.

## Names not yet approved

- The project's final name (Cedar is a placeholder).
- The declarations and generator crate names.
- `otherwise=` for a piecewise default branch.

## Deferred decisions

- FLINT: opt-in, or on by default in published wheels; licensing and packaging
  to confirm.
- Whether recording is on by default: decided by measured cost.
- Whether conditions convert to `bool`: currently they raise; revisit with real
  users.
- What counts as a "fast" check: measured once the engine exists.
- Evidence in depth: the levels may still change.
