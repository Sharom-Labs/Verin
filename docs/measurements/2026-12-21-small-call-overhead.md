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
