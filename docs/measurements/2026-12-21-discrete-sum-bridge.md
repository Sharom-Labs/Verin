# Discrete sums: series edit-to-test and numerical cost

`verin-discrete` owns the exact folds and the helpers numerical evaluation
already used for pending sums, term traversal and convergent tails.
`verin-calculus` still registers the folds at the same point and reexports
the bridge for compatibility. `verin-numeric` now calls the same functions
from their defining crate. The move adds no lookup, dispatch, or wrapping
on the evaluation path.

## Edit-to-test

After warming each graph, append a comment to
`crates/calculus/src/series/recurrences.rs`, then run
`cargo test --locked -p verin-c --test c --timings`. Restore the file and
repeat. The control is `82d33f15`; the split is `e5f5a0c6`. The initial
post-reboot build is excluded from both. Values include Cargo's build
and test-executable times but exclude slot queueing.

| Three successive edits | Before | After |
|---|---:|---:|
| Cargo build | 1.91, 1.42, 1.27 s | 1.33, 1.15, 1.20 s |
| C test executable | 0.05, 0.02, 0.02 s | 0.02, 0.02, 0.02 s |
| Median edit-to-test | 1.44 s | 1.22 s |

The Cargo timings show `verin-numeric` rebuilding in all three control
runs and none after the split. The split also leaves `verin-discrete`
fresh. The facade, session and C still have to rebuild. All six runs
passed the same 59 C tests.

## Numerical cost

Four release legs (before/after/after/before), 51 warmed calls per leg,
one engine worker. Outputs were identical at 40 digits. Compare
floor-adjusted median instructions; elapsed time fell in all four cases
but varied with scheduling on the shared machine.

| Request | Before | After | Change |
|---|---:|---:|---:|
| Finite polynomial sum | 162,951 | 160,603 | −1.44% |
| Mixed geometric sum | 394,478 | 387,836 | −1.68% |
| Infinite inverse-square sum | 2,263,966 | 2,265,579 | +0.07% |
| `sin(1/13)` non-sum control | 46,092 | 46,258 | +0.36% |

The small instruction movements include code placement and measurement
variation (the non-sum control moves too). No runtime layer was added.
