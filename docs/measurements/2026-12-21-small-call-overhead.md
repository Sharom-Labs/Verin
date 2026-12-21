# Small-call overhead in Python and C

Retired instructions per public call, release, before (`f940708d`) and
with the kernel and binding changes (`f3bef83d`). Counts use
`proc_pid_rusage` on macOS arm64 with the disk result cache off. The C
probe uses the same compiled caller against both shared libraries; the
Python probe uses the same CPython 3.15 and script against both extension
builds. Each row interleaves three fresh processes per build. Each
process warms the operation and takes a median of 9 × 10,000 calls for C
or 15 × 20,000 calls for Python. Loop costs are included and shown
separately. Results, including the exact numeric enclosure, are checked
outside the timed interval.

| Warm operation | Python before | Python after | C before | C after |
|---|---:|---:|---:|---:|
| Loop control | 316 | 316 | 5 | 5 |
| Construct integer `7` | 2,940 | 2,842 | 606 | 574 |
| Look up named symbol `x` | 4,179 | 3,389 | 1,931 | 1,080 |
| Construct `sqrt(2)` | 9,246 | 9,142 | 2,741 | 2,394 |
| `x + y` | 3,603 | 3,425 | 1,767 | 1,364 |
| `x * y` | 3,627 | 3,401 | 1,767 | 1,364 |
| Expand `(x+y)(x+1)`, return pending | 25,751 | 12,720 | 3,537 | 2,229 |
| Same expand, also observe the result | 43,886 | 30,762 | 19,194 | 17,758 |
| Substitute `{x: 7}` into `x+y` | 32,088 | 18,528 | 8,295 | 6,626 |
| Numeric `sqrt(2)`, 15 decimal digits | 19,802 | 19,773 | 13,052 | 12,945 |
| Print `x + y` (C frees the returned buffer) | 6,081 | 5,336 | 4,713 | 4,012 |
| Generic Python text dispatch | 8,902 | 8,232 | — | — |
| Python `hash(x)` (trivial context entry) | 1,683 | 1,623 | — | — |
| Python `x == y` (no engine entry) | 1,745 | 1,793 | — | — |

The Python `sqrt` call goes through the declared operation; C uses the
named constructor. These are measurements of the respective public
paths, not a timing of identical glue in two languages. The repeated
expands separate publishing a pending value from evaluating it;
observation in a warm workspace is not cold algebra.

## What was fixed

Stack samples of the baseline pointed to different costs at each layer:

- **Python method lookup:** eager/lazy descriptors made two bound methods
  and used `update_wrapper` on every attribute read. Keep metadata on the
  shared descriptor and only bind the branch used. With the original
  native extension unchanged, the descriptor change alone removed about
  12,000 instructions each from expand and substitute. Bound methods
  still expose their signature, `.lazy`, and report variants.
- **C context and conversion:** reuse the recording settings when the
  effective settings have not changed; avoid allocating a temporary
  argument vector for a short named construction. For scalar arithmetic,
  one operand facts read supplies both shape and the need to observe it;
  dispatch matrices first so a pending inverse can become a solve.
- **Interning and dispatch:** symbol profiles highlighted allocation and
  hashing of an owned composite key on a name hit. Look up ordinary names
  by borrowed text. Deferred calls now borrow the generated argument
  array and own a copy only when interning a new pending value. Registered
  operations reuse the stable hash prefix for the operation name without
  changing fresh-symbol identities or pending keys. Eager observation
  passes already-observed arguments directly, including substitution
  mapping rows, rather than allocating a second copy of the list tree.
- **Printing and numbers:** one-line binary sums no longer allocate sort
  scratch or resolve a term twice just to determine its order. Rounded
  arithmetic looks for the Float head only if it sees a call operand.
  At 15 digits most of `sqrt(2).numeric()` is the actual enclosure and
  checking work; the 0–1% change is not a material numerical speedup.

## Stored Mathematica comparisons

[`sweeps.json`](../../benchmarks/mathematica/sweeps.json) includes
Mathematica 15.0.0 ARM. Its `overhead_expand` loop constructs and actually
expands `(x+k)(y+k)` for distinct `k`. The paired `expand_varying` probe
uses that same loop and checks the final polynomial. These are median
instructions **per iteration** across five fresh processes, not deferred
publication or memo hits:

| 10,000 varying expansions | Before | After | Stored Mathematica | After / Mathematica |
|---|---:|---:|---:|---:|
| Python | 81,546 | 68,954 | 56,919 | 1.21× |
| C | 53,463 | 52,030 | 56,919 | 0.91× |

The stored 1,000- and 100,000-iteration rows give 56,689 and 56,918
instructions per iteration. The single-call core arithmetic references
for `x+y` and `x*y` are 1,429 and 804 instructions respectively: the C
calls are now 1,364 each, and the Python calls are 3,425 and 3,401. Each of
those Mathematica rows has only three samples and very high spread;
these are context, not evidence of a speed ranking. The stored
substitution, printing, and numeric cases use larger expressions,
different output forms, or different precision. There are no matching
stored construction or 15-digit enclosure cases to compare directly.

## Reproduction

Use [`benchmarks/small_calls`](../../benchmarks/small_calls/) from the
repository root. For each revision, build `verin-c-library` and the
Python package in release mode, then snapshot `libverin_c.dylib` and the
`verin/` package (including its extension) together into separate
`before` and `after` directories under `target/`. Compile the C probe
against the baseline library and run the interleaved comparison:

```sh
cc -O3 -Icrates/c/include benchmarks/small_calls/calls.c \
  -Ltarget/before -lverin_c -o target/small-calls-probe
.venv/bin/python benchmarks/small_calls/compare.py target/before target/after \
  --c-probe target/small-calls-probe
```

## Startup repair

The first gate found that the operation hash prefixes made the frozen registry
larger and more expensive to build. A pair of `u128` fields added 32 bytes of
data per entry and raised the entry's alignment. The measured cost was 7,080
additional heap bytes at registry build. The repair (`15423bfc`) hashes the
operation name at dispatch as before, with no prefix cache at startup or on the
first call. It also restores the original C session size and uses one symbol
index with borrowed lookup rather than two workspace maps. Borrowed pending
arguments, stack argument conversion, and the binding and printing changes are
retained.

These are nine interleaved fresh-process pairs of the actual gate test,
`verin::registry::the_registry_builds`, built from `main` (`f30fa1ef`) and
the repair. The test's normal counting allocator measures the same region
on both sides. The gate columns show the original regression and the repaired
run of the six affected crates (692 passing tests, no regression findings).
Fresh-process medians include first-use effects that need not recur when
running all tests in the same binary.

| Registry build metric | Paired main | Paired repair | Failed gate | Repaired targeted gate |
|---|---:|---:|---:|---:|
| Retired instructions | 1,119,593 | 1,104,868 | 1,170,795 | 1,040,237 |
| Allocated bytes | 107,218 | 107,218 | 114,298 | 107,218 |
| Peak heap bytes | 89,320 | 89,320 | 96,400 | 89,320 |
| Allocations | 293 | 293 | 293 | 293 |

All five other flagged tests match main's paired peak heap: C context
re-entry 89,488 bytes; failed-call checking 86,568; matrix certificate
79,603; trigonometric certificate 100,298; empty solving block 89,264.
None allocates more in total. The repaired targeted gate counted 1,049,133
instructions for the re-entrant C test, below the fresh-main median of
1,052,919; its fresh-repair median was 1,059,583. This test is not an
isolated measurement of context creation: it also builds the registry,
enters a call, and handles an error on trying to re-enter it.

Isolating recurring C setup with the registry already loaded gives
9,859 → 9,858 instructions to create and free a workspace and
2,321 → 2,321 to create and free a context. These differences are below
one instruction per lifetime in the unrounded paired medians. No prefix
storage was moved to either object.

The repaired release pair retains the main call-cost gains (rounded retired
instructions per call; same release baseline as the original comparison):

| Operation | Before | Repaired | Change |
|---|---:|---:|---:|
| Python workspace creation | 10,923 | 10,903 | −0.2% |
| Python expand publication | 25,710 | 12,786 | −50.3% |
| Python expand and evaluate | 43,917 | 31,025 | −29.4% |
| Python substitute | 32,122 | 18,651 | −41.9% |
| C add or multiply | 1,767 | 1,397 | −20.9% |
| C expand publication | 3,537 | 2,370 | −33.0% |
| C substitute | 8,295 | 6,794 | −18.1% |
| C varying expand and evaluate | 53,632 | 52,333 | −2.4% |
| Python varying expand and evaluate | 81,707 | 69,395 | −15.1% |

Numeric at 15 digits remains within 0.3% on both surfaces. The repaired
release extension passed 1,553 regular Python and cross-surface tests.
