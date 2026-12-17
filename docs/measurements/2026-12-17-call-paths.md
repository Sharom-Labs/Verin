# Call paths: Cedar vs symrs (2026-12-17)

Retired instructions per Python call (macOS, Apple Silicon, `proc_pid_rusage`),
median of 15 rounds of 20,000 calls, loop included (floor ≈ 330). Both release
builds. Cedar at `8e92bb5`; symrs native API from a build
of 2026-12-12 (branch `unported-packages-continued`), not current symrs main —
redo against a current-main build before quoting. Script: `just/compare_call_paths.py`
(`python compare_call_paths.py cedar|symrs`).

| Call | Cedar | symrs | Cedar / symrs |
|---|---:|---:|---:|
| `x == y` | 864 | 1,715 | 0.50 |
| `hash(x)` | 2,062 | 1,174 | 1.76 |
| `x + y` | 7,875 | 5,398 | 1.46 |
| `x * y` | 7,435 | 5,773 | 1.29 |
| `x / x` (Cedar keeps the guard `x ≠ 0`) | 23,150 | 11,908 | 1.94 |
| `2*x + 3*x` | 33,457 | 48,257 | 0.69 |
| `str(x + y)` | 5,935 | 26,238 | 0.23 |
| `str(big)` | 26,910 | 126,762 | 0.21 |
| `repr(big)` | 26,037 | 126,806 | 0.21 |

`big = (x + 1)**2 * (y + 2) + x*y/3`. Cedar's printer is still the stand-in in the
`cedar` crate.

Findings:
- Construction is the cost: re-adding an already interned `x + y` costs about
  5,600 instructions in Rust alone (direct `ctx.add`), against about 360–740 for
  dispatch and about 1,650 for the binding. The kernel's construction path
  (hashing, intern lookup, canonical sort, facts) is the first performance target;
  "nothing slower than symrs" is not met yet for `+`, `*`, `/`, and `hash`.
- The generic Python entry point costs about 1,900 more instructions than a fixed
  fast path on the same work (`to_text`): keep fast paths for hot operations.
