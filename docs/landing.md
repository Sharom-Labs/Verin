# Landing a branch

Branches land on `main` through the merge gate. One command does the merge and
every check, in order, timed:

```
just gate --merge BRANCH     # merge BRANCH, gate it, and move the branch only on a pass
just gate                    # gate the checkout as it is (lands a resolved conflict)
just gate --detail           # also print the per-step table and the recent gates
just gate --show [N]         # print the last N gates (default 10); run nothing
```

Run it in the `main` worktree. Options: `--jobs N` (build jobs and test
workers, default 2), `--no-skip` (run every extraction check), `--lean-build DIR` (check out the gated
commit in `DIR`, the `lean/` folder of another clean checkout with Mathlib
built, and run the Lean build and audit there).
`--restart-baselines`: when landing on `main`, the test run's numbers replace
each test's baseline samples instead of joining the rolling window; use it
for a change that moves every number at once, such as a build profile.

## What the gate runs

Cheap checks first, so a stale file fails in seconds rather than after a build:

| Step | Command |
|---|---|
| `fmt` | `cargo fmt --all --check` |
| `lean-theorems` | `just lean-theorems --check` (known theorems and the audit's imports) |
| `generate` | `just generate --check` |
| `extract-cache-tests` | `uv run python -m unittest discover -s just/tests` |
| `extract-arithmetic`, `extract-polynomials`, `extract-elementary`, `extract-lean-translation`, `extract-checking` | `just extract-… --check` (Charon and Aeneas from `tools/bin` beside the clone) |
| `clippy` | `cargo clippy -q --workspace --all-targets -- -D warnings` |
| `test` | `just test --workers N` (regular tier; its report gives the build and run split) |
| `test-integer-backends` | `just test-integer-backends` (focused wide arithmetic on Rust and, on supported hosts, [GMP](design/gmp-backend.md)) |
| `doc-tests` | `cargo test -q --doc --workspace` (examples in documentation comments; the test runner builds test targets only) |
| `test-python` | Build and test the Python extension without reinstalling the package. |
| `oracle-build` | `cargo build -q --bin verin-oracle` |
| `angreal` | `just test-verin` in the [prepared Angreal checkout](design/angreal-oracle.md#gate-integration) (`ANGREAL_DIR`), using the binary just built |
| `lean-preflight` | Only shown when it fails: see "The Lean build" below |
| `lean-build` | `lake build Verin Verin.Audit` in `--lean-build DIR`, when given (the library and its axiom audit) |
| `lean-translation-test` | Printer round trips elaborated by Lean in that built project |

The gate stops at the first failing step and prints that step's output.

The Python extension embeds its own cache source stamp, so it can reuse the
unstamped storage library measured by the Rust tests. The Python step tests the
extension from a temporary package, leaving the editable install untouched.
`just test-python` still uses Maturin to build and install that package.

### The Lean build

The Lean build is required, not optional, whenever the gated commit changes
anything under `lean/` (the extraction models included) since its base: the
branch a landing moves, otherwise the merge base with `main`. Without
`--lean-build DIR` such a gate fails before its first step, and it also
fails if no `lean-build` step ran and passed, so a `sorry`, a new axiom, or a
regenerated model the proofs do not cover cannot land on a printed note.
Changes outside `lean/` need no Verin Lean build. The separate Angreal
client test runs even without `--lean-build`.

The gate refuses, before it checks anything out:

- uncommitted changes under `lean/` in the gated checkout: the build sees
  the committed `HEAD` only;
- a `DIR` that is not the `lean/` folder of a git checkout, or whose
  checkout has uncommitted or untracked files (`git status --porcelain`)
  other than Lake's build outputs (`.lake/`): `git checkout --detach`
  would carry them into the build.

Extractions run one at a time on the machine: each `just extract-*` (from
the gate or not, in any worktree) holds `<git-common-dir>/cedar-extract.lock`
while it runs, and waits with a note while another holds it, because Aeneas
can take minutes. The gate has two ways to skip work after a passing extraction check:

1. If the source fingerprint matches, skip both Charon and Aeneas. This covers
   the extracted crate and its transitive normal/build dependencies (including
   unpacked registry or patched sources), Cargo resolution and configuration,
   the compiler environment, the pinned tools and host/Miri libraries, the
   extraction scripts and flags, and the exact model and leaves. Follow symlinks
   to their inputs, including directory links. An unrecognized or unreadable
   input disables the source cache rather than skipping the extraction.
2. Otherwise run Charon with the extraction's roots and exclusions. If the
   resulting LLBC fingerprint matches, skip Aeneas and the comparison. The
   fingerprint includes the LLBC, tool binaries, scripts, and exact model.
   We remove embedded source-file contents on the supported Charon JSON format
   and translate **that same** LLBC when the cache misses. This avoids a miss
   just because an unrelated function in an embedded file changed. File names
   and spans are retained: Aeneas emits them in Lean source comments. Unknown
   formats and unreadable inputs run the full check.

The checking extraction uses a separate Cargo profile with optimizations and
line tables off. It retains dev's debug assertions and overflow checks and runs
the same translation and comparison; ordinary workspace builds are unaffected.

Only successful comparisons seed the LLBC cache. The gate reports separate
Charon, Aeneas and link/compare timings for checks that run. Both caches share
`<git-common-dir>/cedar-gate-history/extract-passed.json`. `--no-skip` bypasses
both caches; a direct `just extract-… --check` also runs both tools. When adding
an arithmetic proof, add its Rust root in `just/extract_arithmetic.py` if the
proof needs a declaration not already reached, regenerate the model, and run
`lake build` in `lean/`.

## The merge

`--merge BRANCH` refuses to start with uncommitted changes, with a merge in
progress, or on a detached HEAD. It detaches HEAD at the checked-out branch's
commit (no files change) and merges there. It then starts a fresh gate worker
from the merged checkout, so changes to the gate or its cache schema take effect
on the merge that introduces them. `main` itself does not move while the gate
runs:

- On a pass, `main` is moved to the gated commit, but only if it is still
  where the gate began (compare-and-swap), and HEAD is reattached. Neither
  touches the working tree, so nothing rebuilds.
- On a failure (or an interrupt), `main` was never touched: the checkout
  returns to it and the gate prints the gated merge's commit, to reproduce
  with `git switch --detach COMMIT` and `just gate`.
- If the merge conflicts, it stops: it lists the conflicted files and leaves
  the merge in place on the detached HEAD. It never continues, never aborts,
  and never deletes a branch. Resolve, `git commit --no-edit`, then run
  `just gate`, which lands the resolved merge the same way (a note in the
  worktree's git directory, `cedar-gate-landing.json`, remembers the target);
  or undo with `git merge --abort && git switch main`.

While landing on `main` the test step updates the baselines as a run on
`main` does (rolling), though HEAD is detached.

Delete a merged branch only after its gate passed, as a separate command.

For a conflicted generated file the list names the command that rebuilds it:
take either side, then run the command (`just generate` for the API, Python,
and C files; `just lean-theorems` for `known.rs` and the audit's imports).

## Shared Lean artifacts

The `just` recipes, gate, and extraction drivers enable Lake's local, input-keyed artifact
cache at `~/.cache/verin-lake`. They also restore artifacts into each checkout
so replay can load them directly from `LEAN_PATH`. This is tooling environment
only; the Lean package does not opt downstream builds into this cache.

The cache grows as Lean inputs change. When no Lean builds are running, use
`just prune-lean-cache` to reclaim its space. It resets only the default shared
cache, not installed toolchains, prebuilt packages, or checkout build outputs.
The next gate can repopulate it from the checkout's current artifacts. To
bypass the cache for a diagnostic, set `LAKE_ARTIFACT_CACHE=false` and
`LAKE_CACHE_DIR` to the empty string (and `LAKE_NO_CACHE=true` to avoid remote
prebuilt caches).

## Nightly checks

Run `nice -n 15 just nightly` (or `just nightly` on Windows). This takes a
snapshot of local `main` without fetching, and only switches the dedicated
`lean-check-nightly` worktree beside the other worktrees. It refuses
local changes or an attached branch there. Preinstall the pinned toolchains,
UV dependencies and compiled Lake packages locally; the checkout links its
packages to `lean-rules/lean/.lake/packages` and never cleans that directory.
On Windows the account must be allowed to create directory symlinks.

Nightly disables both local and remote Lake artifact caching. It removes
its own previous Lean build and runs a clean build and the axiom audit,
followed by the slow checker/Lean crates under the Lean checkout lock. The
remaining Rust slow tier follows, without updating gate baselines. Python's
`slow` marker selects its nightly tier (regular runs exclude it); a checkout
with none reports that explicitly. All five extraction comparisons run
without the gate's cache. Nightly also builds its own `verin-oracle` and uses
the gate's pinned Angreal integration driver; snapshots predating that
driver report it unavailable.

The steps run serially, with `LEAN_NUM_THREADS=1` and no exemption from the
load governor. The UTC-dated report and `latest.md` are written beneath
`nightly/` beside the worktrees; individual logs live under the nightly
checkout's `target/nightly/`. A failed step makes the run exit nonzero;
independent steps continue. The recipe does not schedule itself, push, or
send notifications.

## Timing history

Each gate appends one JSON line to
`<git-common-dir>/cedar-gate-history/<machine>.jsonl`: date, commit, branch, the
merged branch, whether the tree had uncommitted changes, the result, whether it landed, each
step's wall time, and the test runner's build time and edit-to-test time. The
file sits beside the test runner's baselines for the same reasons: timings are
machine-specific, so they are never committed; every worktree shares it; and
`cargo clean` keeps it.

The summary line compares the total with the median of the last 9 passing gates
with the same steps, and prints `ROSE` with the step that rose most when the
total is more than 25% above that median.

## Shared lists

Lists every feature appends to are split so parallel branches do not edit the
same lines. Each list below is sorted with one entry per line: two branches
conflict only when they insert into the same gap. Keep new entries in order.

- **Checkers** (`crates/checking`): each checker module declares a `CHECKS`
  table: the operations it checks (with the checker's declared name) and the
  certificate kinds it reads (with the function that checks them).
  `checkers::ALL` lists the modules. A new check in an existing module edits
  only that module's table; a new module adds its `mod` line and one line in
  `ALL`. Kinds are registered and certificates dispatched from these tables.
- **Benchmark programs** (`crates/benchmarks/src/programs`): each module lists
  its own workload ids in `programs()`; `programs::MODULES` lists the modules.
- **Lean audit imports** (`lean/Verin/Audit.lean`): written by
  `just lean-theorems` from the files under `lean/Verin`. Add the Lean module and
  run it; the gate checks the list is current.
- **Design pages** (`docs/design/open-questions.md` and `docs/design/index.md`)
  merge with git's `union` driver (`.gitattributes`): when two branches both
  append, both additions are kept. Union keeps both sides of any conflicting
  hunk without a check, so it is used only for these append-only pages, never
  for code. When both sides changed one of them, `just gate --merge` says so:
  look at the merged page for duplicated lines.
