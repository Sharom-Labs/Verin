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

## Python binding follow-up

The paired release baseline is the landed small-call repair (`5be23723`)
and the candidate is `1a8630a9`. Both builds use the same CPython and C
caller, with the result cache off. The varying workload uses five
interleaved fresh processes per build. All timed paths check their
answers outside the measured interval. Figures are retired instructions,
rounded to the nearest instruction.

| Surface and path | Baseline | Candidate | Change |
| --- | ---: | ---: | ---: |
| Python add | 3,389 | 2,813 | −17.0% |
| Python multiply | 3,397 | 2,850 | −16.1% |
| Python expand publication | 12,791 | 8,151 | −36.3% |
| Python expand and observe | 31,003 | 20,804 | −32.9% |
| Python varying expansion | 69,435 | 54,182 | −22.0% |
| C expand and observe | 18,079 | 13,203 | −27.0% |
| C varying expansion | 52,674 | 44,685 | −15.2% |

Python now retires **4.8% fewer instructions** than the stored
56,919-instruction Mathematica 15.0.0 observation.
This is neither a fresh Mathematica run nor a timing claim. The paired gap
to C fell from 16,761 to 9,496 instructions; Python is 2.9% above the old C
count and 21% above the new one. C also benefits from the shared evaluation
changes; it passes handles instead of creating Python wrappers and
constructs the host integer once per iteration. Neither benchmark was
changed. Python substitute and numeric changed by no more than 1%;
printing was up 2% in this comparison.

### Binding profile

The baseline stack sample showed argument staging, PyO3 attachment,
Python object allocation/free and decref, and Rust result classification.
`profile_python.py` separates the following warm paths. These rows include
interpreter dispatch and are not additive percentages of the end-to-end
loop.

| Warm path | Baseline | Candidate |
| --- | ---: | ---: |
| `pass` (probe floor) | 348 | 333 |
| `x + 1` | 4,943 | 4,353 |
| `x + one` (`one` is a Verin expression) | 4,928 | 4,317 |
| `a * b` | 4,046 | 3,434 |
| `product.expand` (binding only) | 2,197 | 3,395 |
| `bound()` | 11,133 | 5,257 |
| `product.expand()` | 12,861 | 8,175 |
| Native publication entry | 8,415 | 5,285 |
| `pending.evaluate()` | 16,953 | 11,955 |
| `product.evaluate()` | 16,388 | 11,160 |
| Stale handle, including catching its exception | 17,197 | 10,112 |
| Unknown operation, including suggestions | 846,650 | 847,106 |

- Receiver-only default-deferred methods use the borrowed unary entry.
  The bound method uses `partial`'s native call path; keyword budgets,
  signatures, docs and `.lazy` remain available. Binding alone is a bit
  more expensive, but calling the bound result no longer enters a Python
  forwarding frame or stages a generic argument vector.
- Native evaluation removes a forwarding frame. Common arithmetic heads
  select the base wrapper directly. Pending classification looks up the
  stored originating operation unless a budget wrapper hides it. The
  settings and workspace scopes avoid Python lookups until the particular
  `ContextVar` has been created.
- The samples contain `PyEval_SaveThread` and `PyEval_RestoreThread` on the
  detached paths. A control calling the same `getpid` function via ctypes
  with and without the GIL held costs about 450–535 additional instructions
  for the latter. This is not an isolated PyO3 measurement; the
  [existing design measurement](../design/open-questions.md) puts the PyO3
  handoff at about 600 instructions. Observation still releases the GIL so
  it does not block the signal watcher during an unbounded evaluation.
  Fixed arithmetic retains its attached path. A native bound-call object
  did not materially improve the `partial` result.
- Error conversion stays out of the success path. The stale-handle probe
  includes constructing an engine error and raising/catching it in Python;
  the unknown-operation probe also builds name suggestions. It is not an
  isolated measurement of the Python exception allocator.
- Both surfaces use the same iterative materialization. Leaves no longer
  need a rebuild visit; small walks memoize handles inline. Large walks
  spill to the usual identifier map without changing evaluation order.

To reproduce the phase measurements, set `PYTHONPATH` to the release
snapshot and `VERIN_CACHE=off`, then run
`.venv/bin/python benchmarks/small_calls/profile_python.py`. The `--sample`
mode loops over varying expansions for macOS `sample`.

### Startup and context creation

The cache key log is allocated only when a workspace needs to record a
cache entry or checkpoint. Creating and dropping a workspace retires
10,918 → 10,550 instructions in Python and 9,871 → 9,491 in C. Creating
and dropping a C context is unchanged (2,323 instructions per lifetime).

In the fresh-process Python probe (61 alternating pairs), median import
instructions moved from 185.97M to 185.65M, first workspace from 21,280 to
21,463, and first scoped symbol from 852,056 to 840,605. Peak RSS was
unchanged at 31.2 MiB. The first-workspace median was 183 instructions
higher in that run, 2 higher with the build order reversed, and 175 lower
in a repeat. The recurring probe isolates a reduction in workspace setup.

In 21 interleaved debug-test pairs, the registry test retired 1,131,091 →
1,130,209 instructions with the same 293 allocations, 107,218 allocated
bytes and 89,320 peak heap bytes. The C context contract test retired
1,061,069 → 1,052,433 instructions with one fewer allocation (314 → 313),
48 fewer allocated bytes (113,666 → 113,618), and unchanged peak heap
(89,488 bytes). The context contract test includes workspace creation;
the separate release context probe does not.

After merging the series and gate/cache changes from `main`, a fresh
release pair against the same repair baseline confirmed the result at
`200683e3`: Python varying expansion 69,336 → 54,183 instructions, C
52,270 → 44,271, and C context creation within one instruction. Recurring
workspace costs fell 3.6% in Python and 3.8% in C. Fresh-process import was
0.34% higher, first workspace creation 0.54% lower, and first scoped symbol
0.27% higher; these small changes are comparable to the cold run-to-run
variation. The registry allocation and peak-heap counts were again
identical. The context contract again used one fewer allocation and 48
fewer bytes, with unchanged peak heap.

### Native unary descriptors

On the same workload and using the same repair baseline, `6f2735b`
retired 69,207 → 51,590 Python instructions for a varying expansion,
a 25.5% reduction. This is below both the original C and stored
Mathematica counts. The same paired run measured C at 52,380 → 44,348;
Python still costs about 7,200 instructions more than the updated C build.

The native descriptor binds the receiver without making a Python
forwarder or a `partial`. It resolves the operation on first use; the
engine still validates and publishes it. The generated function supplies
the docs, bound and unbound signatures, and explicit `.lazy` form. Plain
integer operands bypass generic argument classification, and expression
results cross the evaluation boundary without the larger dynamic output
wrapper. Evaluation still releases the GIL. A freelist for expression
wrappers was tried and rejected: it made the varying loop and warm
arithmetic slower.

| Python path | Repair baseline | Native descriptor series |
| --- | ---: | ---: |
| Warm publication | 12,778 | 5,973 |
| Warm expansion and observation | 31,002 | 18,512 |
| Varying expansion and observation | 69,207 | 51,590 |
| Recurring workspace | 10,970 | 10,516 |

The phase probe put `product.expand` lookup alone at about 1,600
instructions (previously 3,378 at `200683e3`) and calling an already bound
method at about 4,900 (previously 5,216). Host integer extraction and
wrapper allocation remain visible in the arithmetic paths. Converting a
stale-handle error and catching the exception costs about 8,100
instructions (previously 10,123). The GIL handoff control is separate
from those phase costs.

In 61 interleaved fresh-process pairs, median import fell by roughly
1,000 instructions out of 178 million; first workspace creation fell
from 21,354 to 21,144 and the first scoped symbol from 739,752 to 724,311.
Peak RSS was unchanged. In a separate control with 21 interleaved
rounds, median C context creation and teardown retired 2,323.3
instructions at the repair baseline, 2,323.1 at `200683e3`, and 2,322.4
with the native descriptors.

## Deferred expansion: locating the remaining Python cost

The generated C `verin_expand` **also** defers by default. Both surfaces
publish and observe the same expansion; the C loop interns `k` once and
Python's two additions each accept the host integer. To separate stages,
`expand_varying_construct` stops at the product and `expand_varying_publish`
stops at the pending result. Each prefix uses a fresh workspace and the
last polynomial is checked outside the counter. Differences of prefix
medians estimate stage costs; they are not individual function timings,
since each prefix has its own allocation and retention pattern.

These are instructions per varying iteration, from nine interleaved
release runs per build on macOS ARM with CPython 3.15.3 and the disk cache
and optional GMP backend off. The baseline is `b4fff6c9` plus the probes;
the C library is unchanged by the Python change.

| Timed endpoint | C | Python baseline | Python after |
| --- | ---: | ---: | ---: |
| Construct the product | 14,637 | 16,774 | 16,790 |
| Publish the pending expansion | 19,176 | 24,445 | 24,033 |
| Observe the expansion | 44,367 | 51,372 | 51,053 |

The baseline Python gap is roughly 2.1k instructions in construction,
3.1k more in publication, and 1.7k more in observation. In the warm binding
probe, fetching the bound method alone cost roughly 1.6k instructions. A
separate GIL handoff control cost about 470 more instructions than the
same ctypes call with the GIL held; this is not an exact per-call PyO3
attribution. The native unary descriptor now caches the declared pending
class with the operation ID. When the result's origin matches that ID,
wrapping needs neither a second node-kind read nor a name-to-signature
lookup. Shape still takes precedence, and budget adapters, eager results,
and stopped computations take the usual classification path. Evaluation
and publication still release the GIL.

Warm publication fell from 5,991 to 5,582 instructions (6.8%), and warm
publication plus observation from 18,474 to 18,047 (2.3%). The varying loop
fell from 51,372 to 51,053 (0.6%), with all nine paired deltas below zero.
That is 0.90× the stored Mathematica result but still 1.15× current C.
Construction and the warm add and multiply controls moved by less than 1%.
In 61 fresh-process pairs, import changed from 177.6M to 178.1M
instructions and peak RSS from 32.6 MB to 32.4 MB. The first workspace
phase rose 6.7k instructions while the first scoped symbol phase fell
10.8k; measured together, the workspace-through-symbol median fell from
704,805 to 700,752 instructions.
