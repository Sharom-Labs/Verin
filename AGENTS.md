# Agents

- A new crate's `Cargo.toml` turns off the unit-test target: `[lib]` with `test = false` (and `test = false` on each `[[bin]]`); tests live in `tests/<crate>/` as one binary per crate.
