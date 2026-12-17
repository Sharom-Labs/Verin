# Build speed and fixed-seed hashing (2026-12-17)

Two iteration-speed questions, measured on branch `build-speed`:

- **A.** Where does `just test`'s edit-to-test time go, and what can be cut
  for free?
- **B.** Can the hash tables keyed by Cedar-assigned identifiers use a
  fixed-seed hasher, and does that make instruction counts repeatable?

Machine: 8 cores (4P + 4E), 24 GB, macOS; rustc 1.99 (Homebrew) until 13:15,
then rustup's 1.100.1 (now pinned on main); sccache as `rustc-wrapper` (user
config); Apple `ld` (ld-prime, `ld-1267`). Other lanes
were building and benchmarking throughout: load averages ran from 4 to 93
(an Aeneas extraction alone holds about six cores, whatever the cargo job
cap). Wall times are therefore only compared within back-to-back pairs
(A/B/A/B, alternating which goes first), with the 1-minute load average
recorded at each start, and reported as ratios. From 12:05 the machine-local
A machine-local Cargo configuration caps every cargo run at 2 jobs; all final
pairs run at 2 jobs.

## A. Edit-to-test

### Where the time goes

`just test` builds every test binary (`cargo test --no-run --workspace`) and
then runs the regular tier. With nothing to rebuild the whole run takes
0.9 s (cargo's no-op check 0.14 s, then the 1,379 regular tests): **edit-to-test is
almost all compiling and linking.**

What one edit rebuilds with main's settings (`cargo test --no-run --timings`
after adding a private function to the crate's `lib.rs`; units = rustc
invocations; cargo has no early cutoff, so a body edit rebuilds the same
units as a signature edit):

| Edit in | units | libraries | empty unit-test targets | examples | integration test binaries | binaries |
|---|---:|---:|---:|---:|---:|---:|
| kernel | 80 | 25 | 27 | 6 | 21 | 1 |
| core-functions | 53 | 5 | 22 | 6 | 19 | 1 |
| a leaf area (solving) | 28 | 5 | 11 | 4 | 7 | 1 |
| one test file | 1 | | | | 1 | |

- **No crate has a unit test** (every test lives in `tests/`, one binary per
  crate, already the consolidated layout), yet `cargo test` compiled every
  library and binary a second time with `--test` and linked an empty test
  binary for each: 39 extra units on a full build, 27 on a kernel edit,
  including `cedar-python`'s pyo3 cdylib, linked only to run zero tests.
- **Examples are built by `cargo test`** to check they compile: six
  measurement programs, each linking the whole engine on every edit
  (`test = false` on an example does not stop that; only target selection
  does).
- The rest is real work: the edited crate, every crate above it, and every
  test binary that links one of them.
- **Linking** is not dominant: an edit to one test file (compile and link one
  test binary) takes about 1 s; test binaries link in parallel.
- **The critical path** of a kernel edit is kernel → checking (the largest
  crate, 13k lines, the slowest library unit) → storage → cedar (the facade)
  → c (its cdylib link) → c's test binary: about 3.6 s with rustc 1.100.1,
  against 20 CPU-seconds of units in all, so at 2 jobs the build is
  CPU-bound, not path-bound (see job scaling below).
- **The `cedar` facade** is a dev-dependency of the tests of
  algebraic-numbers, calculus, integration, and linear-algebra, and a
  dependency of c and benchmarks, so any edit to any area crate relinks those
  six test binaries plus `cedar-benchmarks`' library and binary, and they
  wait for the whole engine.

### What changed

1. `[lib] test = false` in every crate and `test = false` on the four
   binaries (`cedar-benchmarks`, `cedar-generate`, `cedar-test-runner`, and
   `osr-rules` from the newly merged osr crate): no unit-test targets. A new
   crate needs the same two lines; worth an AGENTS.md line.
2. The test runner builds with `cargo test --no-run --tests`: test targets
   only, so no examples and no libraries built just for doc tests (the
   webassembly library). Packages without tests are a no-op, not an error.
   `cargo clippy --all-targets` still compiles examples and libraries.

Neither changes any release or bench artifact.

Same toolchain on both sides of every pair. The coordinator replaced
Homebrew's rustc 1.99 with rustup's 1.100.1 at 13:15, so there are two sets.

Before/after: back-to-back pairs, the build command as the runner runs it
(`cargo test --no-run`, plus `--tests` on the branch) after one edit; load =
1-minute load average at each start.

rustc 1.100.1, after merging main, 2 jobs, both changes (2 pairs each):

| Edit in | units before → after | wall before (s) | wall after (s) | after / before | load |
|---|---|---|---|---|---|
| kernel | 80 → 46 | 17.0, 20.2 | 11.0, 10.7 | 0.64, 0.53 | 31–53 |
| core-functions | 53 → 24 | 14.3, 12.1 | 7.7, 7.1 | 0.54, 0.58 | 44–49 |

rustc 1.99 (Homebrew), before the merge, 2 jobs,
only change 1 (examples still built on both sides; 3 pairs each):

| Edit in | units before → after | after / before per pair | load |
|---|---|---|---|
| kernel | 78 → 50 | 0.65, 0.67, 0.62 | 5–63 |
| core-functions | 51 → 29 | 0.66, 0.46, 0.33 | 5–26 |
| a leaf area (solving) | 28 → 16 (12 with change 2) | 0.60, 0.57, 0.59 | 5–16 |
| one test file | 1 → 1 | 1.19, 0.98, 1.17 (same work) | 4–17 |

**A typical edit's rebuild is 35–45% shorter**; the work (sum of rustc
times) drops by the same share, so lanes building in parallel also get the
CPU back. Editing only a test file is unchanged.

Unpaired observation: the switch from Homebrew's rustc 1.99 to rustup's
1.100.1 roughly halved every unit (a kernel edit on main's settings summed
78–113 CPU-seconds of rustc before, 33–40 after, at comparable load).
Rustup's compiler is built with PGO; that alone was worth more than all of
the above.

### Tried and not changed

- **`debug = false` instead of `"line-tables-only"`** in `[profile.dev]`:
  3 back-to-back pairs per scenario at load 25–43 gave kernel 0.96×,
  core-functions 1.05×, a leaf edit 1.03× — no clear win, and it would lose
  file and line in backtraces. Not changed.
- **lld**: not installed (no `ld64.lld`, no `rust-lld` in the Homebrew
  toolchain); not tried. Linking is not the bottleneck (see above), so the
  expected gain is small.
- **`cargo nextest`**: not needed. The runner already builds once, runs each
  binary's regular tier in worker processes in parallel, and adds the
  calibration, instruction, and memory measurements nextest lacks; nextest's
  process-per-test model would add about 1,400 process starts. It does not
  touch build time, which is 99% of edit-to-test.
- **Job scaling** (the coordinator's question, a kernel edit through the
  whole runner, `CARGO_BUILD_JOBS` and `--workers` 1, 2, 4, 4, 2, 1):
  measured at 12:45–12:52 through
  the whole runner while an Aeneas extraction held about six cores and with
  Homebrew's 1.99: 80–91 s at 1 job, 85–95 s at 2, 70–77 s at 4. Not
  trustworthy. The unit timings answer the question better: at 2 jobs, a
  kernel edit's units keep both jobs busy the whole time (sum of unit times
  ÷ span = 1.93–1.98 in all twelve 1.100.1 builds above), and the critical
  path (kernel → checking → storage → cedar → c → c's test binary) is about
  3.6 s of the 10.7 s. So a lane's build is CPU-bound at 2 jobs: 1 job would
  take about twice as long (about 20 s), 4 jobs about 5.5–6 s before the
  critical path dominates. The CPU work per edit is the same at any job
  count, so for total throughput the machine carries about four lanes at 2
  jobs each (or eight at 1) with no loss; above 4 jobs per lane cores start
  to idle in the tail.

### Test profile: optimize hot crates?

The coordinator asked whether optimizing hot crates in the test profile
keeps certificate checks under 1 ms. Two variants against the current
settings (`opt-level` 0 except arithmetic and generate at 2), full regular
tier, per-test instructions from the runner (robust to load):

| | O0 (now) | `opt-level = 1` for kernel, core-functions, polynomials | `opt-level = 1` for every crate |
|---|---:|---:|---:|
| instructions, all 982 measured tests | 1.45 G | 1.00 G (0.69×) | 0.44 G (0.30×) |
| median per-test ratio | | 0.61 | 0.26 |
| tests over 0.5 ms | 88 | 35 | 18 |
| tests over 0.8 ms | 9 | 0 | 1 |
| `radicals_are_proved` | 854 µs | 617 µs | 411 µs |
| `real_roots_with_multiplicity_are_proved` | 698 µs | 524 µs | 311 µs |
| full rebuild (one run each, 2 jobs, rustc 1.99) | 83 s | 98 s | 192 s |
| kernel edit, rustc 1.100.1, pairs against O0 | | 1.20, 0.95 | not measured |
| core-functions edit, pairs against O0 | | 0.84, 0.92 | not measured |

`opt-level = 1` on the three hot crates takes about a third of the test
instructions away and every test under 0.8 ms, at no measurable cost to an
edit (the pairs scatter both ways around 1.0) and about 18% on a full
rebuild. Optimizing every crate cuts tests to 0.3× but doubles a full
rebuild and makes every edit compile its dependents optimized. The cost of
either is debuggability (variables optimized out in those crates). Tests
take under 1 s of a 10 s edit-to-test, so the gain is mostly headroom under
the 1 ms budget rather than wall time. Adopted for the three hot crates
(decided after this measurement; `Cargo.toml`). It shifts every test's
instruction baseline at once, so it lands with `just gate --merge BRANCH
--restart-baselines`: the landing run's numbers replace the samples instead
of taking two runs to win the median (`--baselines restart` in the runner).

### Recommended (done or decided in section C)

Expected savings are per edit, from the unit timings of a kernel edit on
this branch with rustc 1.100.1 (46 units, 20.4 CPU-seconds, 10.7 s at 2
jobs).

1. **Split the benchmark harness from its programs.** `cedar-benchmarks`'
   tests exercise the harness (options, comparison, measurement), but the
   crate links the whole engine, so every engine edit rebuilds its library,
   binary, and test binary: 1.5 CPU-seconds (7%) and three units that can
   only start after `cedar`. An engine-free harness crate
   (tests) plus a programs crate (the binary) would drop all three from
   every edit.
2. **Tests that need only a few areas should not dev-depend on `cedar`.**
   Six test binaries link the facade. A leaf-area edit rebuilds 12 units
   after this branch; without the facade dev-dependencies it would be the
   area, `cedar`, the bindings, and the area's own tests: about 6. Needs a
   way to build a registry from a list of areas in test support.
3. **Take `checking::format` (value serialization) out of `cedar-checking`.**
   `cedar-storage` and `cedar-c` use only the format and the theorem list,
   yet wait for the whole of checking, the slowest crate on the critical
   path. A small format crate would let storage build beside checking
   (about 1.1 s, a third, off the critical path; this matters once lanes
   get more than 2 jobs).
4. **Split `cedar-checking`** (13k lines; the frontend is single-threaded
   per crate) along its checkers: the biggest remaining single unit.
5. **Move the C cdylib into a thin wrapper crate.** `crate-type = ["cdylib",
   "rlib"]` links the shared library on every edit (0.9 CPU-seconds, 4%, on
   the critical path) although the Rust
   tests use the rlib; only the slow-tier C program test needs the dylib
   (and builds it itself when missing).
6. **Doc tests never run.** `just test` never ran them before either; four
   crates have examples in doc comments (cedar, declarations, storage,
   parsing). Either mark them `ignore`/`text` or add a doc-test step to the
   slow tier.

## B. Fixed-seed hashing

### What changed

- The kernel exports `IdMap<K, V>`, `IdSet<T>`, and their hasher `IdHasher`
  (`crates/kernel/src/id_map.rs`): Fibonacci multiplicative hashing, one
  multiply per written word, the same in every process. No dependency, no
  unsafe. The three copies of the same hasher in algebra, calculus, and
  rewriting are gone.
- Every table keyed by handles, symbol or function identifiers, positions,
  or exponent vectors uses it (54 files, including code merged from main
  since: limits, Gruntz, Risch, Lean terms).
- Linear algebra keeps its own packed-monomial hasher: its keys can differ
  only in their high bits, so it folds the high half into the bucket bits.
  A shared hasher with that fold cost every handle lookup two instructions:
  `count_ops` and `free_symbols` on large expressions were 2.2% slower in the
  first A/B, and the same as main once the fold was dropped from `IdHash`.

### Classification

| Table | Key | Hasher |
|---|---|---|
| memo, visited, and index tables in algebra (expand, together, fraction and polynomial reading, generator collection), calculus (derivatives, series, limits, Gruntz), rewriting (replace, substitute, rules, rule nets and signatures, structure), conditions (assume), integration (dependence, reading, Risch), core-functions (guards), elementary-functions (definedness), checking (evaluation, Taylor jets, points, lifted values, roots, recording traces, Lean terms, value format), algebraic-numbers (certificates) | `Expr` handles, `FunctionId`, `SymbolId`, positions | `IdMap`/`IdSet` (fixed) |
| kernel assumed-facts scope | `Expr` | `IdMap` (fixed) |
| checking Gröbner term sums | exponent vectors `Vec<u32>` | `IdMap` (fixed) |
| linear-algebra sparse accumulator | packed monomial `u64` | own fixed hasher with fold (unchanged) |
| kernel intern table | 64-bit content hash | pass-through (unchanged) |
| kernel `symbol_index` | symbol name and decorations | std, random seed (user text) |
| kernel `pending_index` | content key of user-supplied arguments | std, random seed |
| parsing `names` | parsed names | std, random seed (user text) |
| api and c `BY_NAME` | operation names | std, random seed (text) |
| storage save `seen`, disk `filter` | saved names; content digests of files on disk | std, random seed |
| algebraic-numbers isolation cache | user polynomials (coefficients) | std, random seed (user content) |
| lean `run` | claims (statement text) | std, random seed |
| test runner, benchmarks, generator, tests | text, test data | std (tools and tests) |

Note for the web-demo threat model: the kernel's intern table already uses
the unkeyed content hash directly, so random seeds on the other store
tables do not by themselves make the store flood-proof.

### Repeatability

Per-process instruction counts of the main build (`a82b735`) and this branch
before the merge (`51ed324`), both release, same toolchain (1.99), from
`cedar-benchmarks child`: each process runs the workload after a warm-up and
keeps its cheapest of N runs (the cheapest drops preemption and interrupts,
which the counter includes). Load 30–70.

| Workload | build | processes × runs | per-process minimum (range) | spread |
|---|---|---|---|---:|
| `TimeExpand.time_expand_nothing_todo` | main | 20 × 60 | 85,800–86,260 | 0.54% |
| | branch | 20 × 60 | 82,028–82,682 | 0.80% |
| `TimeExpand.time_expand_arit` | main | 20 × 60 | 147,806–148,422 | 0.42% |
| | branch | 20 × 60 | 145,958–146,550 | 0.41% |
| `TimeMatrixGetItem.time_*_getitem` | main | 16 × 30 | three modes: 134,531 / 136,371 / 138,1xx | 2.69% |
| | branch | 16 × 30 | 139,932–139,970 | 0.03% |

- **The random hash seed is not what made `time_expand_nothing_todo`
  bimodal.** With the cheapest of 60 runs per process neither build is
  bimodal; the remaining 0.4–0.8% spread is the same in both and is noise
  from the loaded machine. SipHash costs the same for every seed; a seed only
  changes probe lengths, worth a few instructions per lookup. The 85k/91k
  modes seen in `just bench` came from its per-process medians of 9 runs on
  a loaded machine.
- **`TimeMatrixGetItem` does have per-process modes on main** (134.5k,
  136.4k, 138.1k; the same with `MallocNanoZone=0`, which only shifts
  them), and the branch has one (139.9k, spread 0.03%). But intermediate
  builds that also used fixed hashers everywhere (the first two versions of
  this change) still showed the modes, so they are not caused by hash seeds
  either; the most likely cause is code whose instruction count depends on
  addresses (for example `memcpy` paths chosen by alignment under address
  randomization), which code layout makes visible or not. At 25 calls of
  about 5,600 instructions each, the branch's single value is 1.3% above
  main's most common mode and 4.0% above its lowest one; `just bench` rates
  the row "same" (noise 5.4%).
- What fixed seeds do guarantee: no table's probe sequence differs between
  processes, so any remaining per-process variation has another cause.


### A/B against main

**Before the merge** (branch `51ed324` against main `a82b735`, rustc 1.99,
`just bench --compare`, 5 processes per build, alternating, load 67–93):
391 workloads, none flagged slower or faster, geometric mean B/A 1.0011,
median |ln(B/A)| 0.0021. Every row above 1.008 or below 0.98 (48 rows) was
rerun as 8 processes per build, cheapest of 15 runs each:

- faster: `TimeExpand.time_expand_nothing_todo` 0.953,
  `TimeExpand.time_expand_arit` 0.982, `TimePolyManyGens` 0.985,
  `TimeManualIntegratePolynomial[1]` 0.994, printing of large polynomials
  0.994;
- within ±1.5% (the reruns' own spread): the matrix inverse, determinant,
  rank, and rref rows, PREM and subresultant rows, katsura, Cholesky and LU
  solves;
- `TimeMatrixGetItem` 1.040 (see Repeatability: main's per-process modes
  against the branch's single value; not a hash-seed effect, and rated
  "same" by the harness).

The first version of the change (with the fold in the shared hasher) had
three rows flagged slower, `count_ops` 1.022, `free_symbols` 1.023, and
`manual_jacobian_wrt_functions` 1.025; dropping the fold brought them to
0.999, 0.998, and 1.013 ("same", noise 1.6%).

**After merging main** (branch `56e7258` against main `888d3a0`, both
rustc 1.100.1, 5 processes per build, load 24–52): 444 workloads; geometric
mean B/A 0.9987, median |ln(B/A)| 0.0041.

- Flagged faster: `TimeIntegrationRisch02.time_doit[1]`/`[2]` and
  `time_doit_risch[1]`/`[2]` 0.90–0.92 (Risch code merged from main, whose
  `seen` sets now use `IdSet`), `TimeManualIntegrateIBPChain[2]` 0.963,
  `TimeManualIntegrateSubstitutionSearch[3]` 0.954. Rerun (8 processes,
  cheapest of 15): 0.900–0.924, 0.969, 0.955 — confirmed.
- Flagged slower: three `test_rs_series` rows at 1.029–1.049 with noise
  2.6–4.8%. Rerun (8 processes, cheapest of 15): 0.9935, 0.9975, 0.9961; the
  other series rows 0.998–1.016, and the two highest again (12 processes,
  cheapest of 30): `sin(a + b + c)` 128,433 against 128,287 (1.001),
  `tan(sin(a**2 + 4) + b + c)` 546,645 against 545,973 (1.001). Not slower.
- `TimeExpand.time_expand_nothing_todo` 0.959 and `time_expand_arit` 0.986
  on the rerun; `TimeMatrixGetItem` 138.0k on the branch against main's
  modes of 136.3k and 138.1k.

Nothing is slower.

## C. Follow-up (branch `build-speed-2`)

Same machine and toolchain (rustc 1.100.1), 2 jobs, load 34 to 81
throughout (other lanes building). Each structural change was measured
against the commit before it: an A/B pair run twice in alternating order,
the same probe edit (a private function added to `lib.rs` of the kernel, and
of calculus as a leaf area), `cargo test --workspace --no-run --tests`
(what the test runner builds). Units are exact; wall-time ratios (after over
before) carry the load's noise and are only indicative.

| Change | kernel edit: units | ratio | calculus edit: units | ratio |
|---|---:|---|---:|---|
| (a) engine-free `cedar-benchmark-harness` apart from the programs | 43 → 40 | 0.78, 0.88 | 14 → 11 | 0.89, 0.99 |
| (b) area tests build a registry of the areas they use, not `cedar` | 40 → 40 | 0.85, 1.18 | 11 → 9 | 0.78, 0.82 |
| (c) `cedar-format` (formats, recorded steps, theorem list) out of `cedar-checking` | 40 → 41 | 0.93, 0.94 | 9 → 9 | 0.95, 1.01 |
| (e) thin `cedar-c-library` builds the C shared library | 41 → 41 | 1.08, 0.96 | 9 → 9 | 0.93, 0.89 |

- **(a)** The programs crate (`cedar-benchmarks`) has no test target any
  more, so `cargo test --tests` does not build it at all on an engine edit;
  the harness's tests (definitions, runner, measurement, comparison) link no
  engine. That every workload has a program is checked by every `just bench`
  run and, for the matching rule itself, by a test with synthetic ids.
  `just bench --compare` overlays the harness crate too and still builds
  commits from before the split.
- **(b)** The tests of algebraic numbers, calculus, integration, linear
  algebra, and solving build their registry from the areas they use
  (`tests/<crate>/engine.rs`, the same pattern as the other areas' tests).
  A calculus edit no longer rebuilds the algebraic-numbers and
  linear-algebra test binaries, and none of these tests waits for `cedar`
  (which waits for every area). No helper in `cedar-test-support`: it would
  need the kernel, and then every test binary that does not (arithmetic,
  test runner, harness) would rebuild on a kernel edit.
- **(c)** Storage and the C bindings now depend on `cedar-format`, not on
  `cedar-checking` (storage only in its tests); storage builds beside the
  checkers. One unit more on a kernel edit (the small format crate), about
  the same work.
- **(e)** `cedar-c` is an rlib only; its unit fell from 1.22–1.51 s to
  0.80–1.21 s (no shared-library link) on every edit that reaches it. The
  slow-tier C program test now always runs `cargo build -p cedar-c-library`
  (before, a library left from an older build was used as is) and finds the
  target directory from `CARGO_TARGET_TMPDIR` (with Cargo's new build
  directory layout it had looked in the wrong place).

Altogether a calculus edit went from 14 units to 9, and a kernel edit from
43 to 41.

**(d) Splitting `cedar-checking`: not done.** At 2 jobs an edit's wall time
is about its total unit time divided by two, so what matters is work, not
the critical path. A kernel edit rebuilds checking whatever its shape. An
edit inside checking rebuilds 15 units, 13.5 unit-seconds, of which the
checking library is 1.9 s (14%); the other 11 are test binaries that link
it, which a split does not remove (every area's tests use the checkers).
Splitting would save at most about 1.4 unit-seconds, 0.7 s of wall time,
on edits inside checking. Its modules also form one chain (matrices →
polynomial → derivatives → limits → Lean scripts → recording), so the
pieces would still build one after another.

### Test profile

`opt-level = 1` for kernel, core-functions, and polynomials is adopted
(`Cargo.toml`, per section A's table). It moves every test's instruction
baseline at once, so the landing should use `just gate --merge BRANCH
--restart-baselines`: the landing run's numbers replace each test's samples
(`--baselines restart` in the runner) instead of taking two runs to win the
median.

### Doc tests

Two crates had examples in documentation comments that compile:
declarations (run by nothing so far) and `cedar` (marked `ignore`). The
cedar example is now a real one, and the gate runs `cargo test -q --doc
--workspace` after the tests (4.6 s on a built tree, most of it rustdoc
reading every library; under 1 s of it compiles and runs the two
examples). Converting the examples to tests was the alternative; running
them keeps the documentation itself honest for the same cost.

### Gate safety

`just gate --merge BRANCH` used to commit the merge onto `main` before the
checks, so a failing gate left `main` broken. It now merges on a detached
HEAD at `main`'s commit (no files change), runs the steps there, and only
on a pass moves `main` with a compare-and-swap (`git update-ref` against
the commit it started from) and reattaches HEAD; neither touches the
working tree, so nothing rebuilds. On a failure or an interrupt the
checkout returns to the untouched `main`, and the gate prints the gated
merge's commit to reproduce it. A conflicted merge stops as before, left
in place on the detached HEAD; `just gate` after resolving lands it the
same way. While landing on `main` the test step passes `--baselines
rolling` (HEAD is detached, so the runner's automatic mode would otherwise
not update main's baselines). Checked in a scratch repository: pass,
failing step, unknown branch, conflict then resolve, conflict then abort,
and `main` moved during the gate.

