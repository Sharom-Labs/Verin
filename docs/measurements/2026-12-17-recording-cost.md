# Recording cost (2026-12-17)

Retired instructions (macOS, Apple Silicon, `proc_pid_rusage`), release build,
median of 7 fresh workspaces after a warm-up run. Workload: 200 rounds of
construction (like-term sums, merged powers, distributed powers, cancelled
inverses, exact roots), `crates/checking/tests/checking/workload.rs`; script:
`cargo test --release -p cedar-checking --test checking recording_cost -- --ignored --nocapture`.
Branch `checking` after merging main with the kernel speed work.

| Configuration | Instructions | vs off |
|---|---:|---:|
| recording off | 81,672,757 | |
| recording off, A/A repeat | 81,915,955 | +0.30% |
| recorder attached, `recording = false` | 81,696,517 | +0.03% |
| `recording = true`, no recorder (settled-call shortcut skipped) | 84,823,940 | +3.86% |
| recording on, 4,766 construction steps kept | 94,548,301 | +15.76% |

- Full recording costs about 16% on construction-heavy work: about 3.9% from
  skipping the settled-call shortcut and about 2,000 instructions per kept
  step (argument copy, citation list, one lock and push). By the approved rule
  ("on by default if full step recording costs only a few percent"), recording
  stays **off by default**.
- The hook when off, against main's kernel and core functions on the same
  workload (paired builds, 3 runs each): 81.39 M → 81.83 M, about +0.5%. Build
  layout alone moves this by about 0.2–0.3% (a build adding only the one-word
  `Construction` field measured +0.24%), so the true cost is between 0.2% and
  0.5%: a one-word field, one branch after each rule, one cold branch per
  citation.
- Ideas if recording should get cheaper: keep the settled-call shortcut for
  calls whose construction cited nothing (record "settled" separately), and a
  per-thread step buffer instead of one lock per step.
