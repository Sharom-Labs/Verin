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
