# Agents

- A new crate's `Cargo.toml` turns off the unit-test target: `[lib]` with `test = false` (and `test = false` on each `[[bin]]`); tests live in `tests/<crate>/` as one binary per crate.
- The repository and its history are public. Tracked files and commit messages describe the work and its reasons, not how it was organized: no agent, lane, model, or tool names; no quotations of private conversations ("the user said"); no machine, path, host, or runner details; measurements of other systems, such as Mathematica, are fine, with their version and methodology recorded; no links to or mentions of upstream issue trackers.
