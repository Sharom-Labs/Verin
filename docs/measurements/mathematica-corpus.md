# Real Mathematica corpus

The corpus tools read the local Mathematica Stack Exchange XML dump. They keep
standalone display-code calls in a restricted symbolic grammar. They do not
send post code verbatim to the kernel: the parser rejects assignments, I/O,
plotting, undeclared function calls, notebook references, and external contexts;
the renderer uses a closed set of mathematical heads and renames free symbols.
The filter intentionally misses programs, multi-statement blocks, and much of
Wolfram Language. The selection is not representative of all Mathematica usage.

## Reproduce locally

With the dump and its `mathematica-function-usage.json` already installed:

```sh
just mathematica-corpus extract
just mathematica-corpus --sample-seed 42 --count 60 reference
cargo build --release --locked -p verin-benchmarks --example sweep
just mathematica-corpus compare
just mathematica-corpus rank
```

To use only an existing checkpoint, without starting a Wolfram kernel:

```sh
just mathematica-corpus --output PATH --rank-by-answer rank
just mathematica-corpus --output PATH --executable PATH_TO_SWEEP replay
```

`--rank-by-answer` orders observed unsupported blocks with successful cached
answers by function and argument form. `replay` reruns the local engine for
those blocks and prior translation failures. It usually reports whether a
comparison can be prepared; preparation is not agreement. Closed `NSolve`
inputs that return a complete finite set through the exact solver can also be
compared offline. That check matches the distinct cached points against
numerical enclosures with a relative tolerance of `10^-12` (absolute floor
`10^-12`); it does not check root multiplicities or claim exact equality.
Ambiguous matches are inconclusive. For conditional `Reduce` results,
comparison treats a result as a relation over unknowns and parameters. It
requires the engine's cases to cover the comparison domain and respects the
order of overlapping cases; unsupported solution sets are not dropped. Image
families can be compared as graphs when each free parameter appears unchanged
in an output coordinate. The resulting relation retains the parameter domains,
restrictions and equations for dependent coordinates. Long flat disjunctions
in a finite point-set reference remain flat rather than consuming the syntax
depth limit. An explicit real domain applies to free parameters as well as
to the requested unknowns. The comparison binds both, but the solver solves only for the
requested unknowns. For an explicit legacy elimination list, the adapter
solves for both groups and projects the complete finite tuple set onto the
requested output variables. Partial or infinite sets are not projected.
When the variable list is omitted, the adapter infers variables only in the
binder-free elementary grammar. `NSolve` also accepts bare integer-polynomial
residuals as zero equations. Parameterized complex `Solve` comparisons can
use the first finite case on a dense domain. The comparison must verify that
all excluded polynomials are nonzero and compare the points on the entire
remaining domain; it reports this scope as `generic-complex-point-set` and
makes no claim about exceptional parameter values.
For bounded integer equations and inequalities, the solver enumerates all
points only when the input proves a finite box within the search budget. An
offline replay of 1,205 cached rows recovered five complete integer point
sets. A separate exact tuple check matched each set to its cached
Mathematica result: 165550/1 (1 point), 10373/1 (54), 10373/2 (54),
10373/3 (48), and 121337/1 (168). No new reference evaluations were needed.

Both commands leave the checkpoint unchanged.

Omit the sample seed and count for a full reference pass. References and
results are appendable and resume by post, block, and normalized expression;
identical inputs reuse a reference. Use a fresh output directory under
`datasets/` for a different kernel version or to redo earlier classifications.
The reference pass uses a niced Wolfram kernel, one measurement per distinct
input, a 10-second and 256 MiB per-call bound, and a two-hour invocation cap.
Verin timing is one measured call without a warm-up. For nested calls the
measured region includes the nested evaluation and its input binding. Neither
timing includes process startup or result verification. Both are screening measurements, not
stable speed estimates. No source snippets or reference answer strings belong
in the repository; attribution is by Stack Exchange post ID and code-block
number, using the local dump and its CC BY-SA license metadata.

`Agrees` means the restricted answer check decided equality (e.g. exact
numeric solution sets or eigenvalue multisets); for indefinite integrals it
checks the derivative of the difference. `Disagrees` requires the check to
decide inequality. `Unsupported` also includes missing answers or inconclusive
checks. `Translation-failed` indicates that an input or output could not be
represented in the comparison subset. Series with explicit reference order
are checked against both the engine cutoff and the polynomial part. Guards are
not discarded: a guarded answer without matching input assumptions is outside
the comparison contract. `rank` orders operations and forms by eligible blocks
that need an unsupported feature; whole-dump post frequency is shown only as
context. Wolfram Demonstrations are excluded.

## Pilot results

The dump produced **4,506** accepted blocks in **3,636** posts, with **4,363**
distinct normalized inputs. The seed-42 sample selected 60 blocks across
operation heads. Wolfram Engine 15.0 returned 43 completed answers; six timed
out and 11 remained unevaluated. Including other blocks identical to selected
inputs gave 65 comparison rows: **7 agreed, 0 disagreed, 52 unsupported, and 6
translation-failed**. Among operation heads with a usable reference and an
unsupported row, high-frequency heads in the dump included `Solve`, `Limit`,
`Sum`, and `Reduce`. These are coverage signals, not correctness rates.

Agreements (post/block; timing in milliseconds):

| Post/block | Operation | Wolfram | Verin |
| --- | --- | ---: | ---: |
| 69889/3 | D | 0.015 | 0.010 |
| 287442/1 | Expand | 0.027 | 0.019 |
| 104100/10 | Expand | 0.027 | 0.047 |
| 161109/3 | D | 0.021 | 0.022 |
| 97022/1 | Det | 0.092 | 0.045 |
| 50695/2 | Limit | 55.072 | 0.055 |
| 257468/1 | Simplify | 4.095 | 0.322 |

Translation failures: 77415/1, 242111/1, 162326/1, 276468/2, 171370/5, 242068/3.

Unsupported: 201625/2, 6191/1, 276767/2, 284788/2, 33917/2, 108884/1,
109713/1, 191710/1, 126372/1, 129407/1, 115833/1, 256260/1, 221336/1,
88862/1, 244851/3, 105944/2, 183907/2, 213248/1, 304596/1, 259599/1,
238033/1, 114343/1, 33682/1, 40789/1, 11500/3, 4517/1, 178741/1, 167169/1,
96836/1, 3263/1, 3263/2, 211878/2, 311108/2, 172099/2, 194707/1, 44943/4,
297857/2, 172870/5, 87602/2, 87592/2, 56648/3, 157180/2, 288068/1, 154509/1,
180624/1, 167224/1, 206440/4, 228574/3, 126156/5, 277635/7, 304453/1, 282262/3.

## Capped reference run

Wolfram Engine 15.0 recorded 829 blocks in the first two-hour window and
975 more after resuming. Both windows reached the wall-clock cap while
waiting for the shared kernel lock; waiting behind gates also counted toward
the cap. The checkpoint now has **1,804 of 4,506 blocks** (1,773 distinct
inputs): 1,308 usable answers, 254 unevaluated expressions, 138 evaluation
timeouts, 15 failures, 10 oversized answers, and 79 driver-level failures.
Wolfram reported 33.5 minutes of evaluation time for the distinct inputs
with recorded timings. **2,702 blocks have no reference row**, so this is
not a completed full reference pass. The checkpoint can resume without
repeating the recorded rows.

## Ranked coverage gaps

The comparison used the release sweep from `5782986f`. Reusing references
for identical normalized calls let it classify **1,869 blocks**: 145 agreed,
0 disagreed, 1,380 were unsupported, and 344 failed translation. Of the
unsupported rows, **861 had a usable Wolfram answer**; the other 519 reflect
unavailable references, not missing Verin features. The agreement subset and
its speed ratios are not a correctness rate or a speed benchmark.

`rank` counts real blocks, not distinct normalized inputs or all posts that
mention a function. “Known unsupported” combines unsupported input forms
proved by translator preflight over all 4,506 blocks with unsupported
comparison rows that had a usable reference. These overlap and must not be
added together. The count includes comparison limitations, such as unchecked
series orders. Translation failures are separate. An optional `--observed`
file can seed the ranking when only pilot comparison rows are available.

| Operation | Eligible blocks | Known unsupported | Unsupported with usable reference |
| --- | ---: | ---: | ---: |
| Reduce | 556 | 556 | 182 |
| DSolve | 532 | 532 | 105 |
| Solve | 918 | 491 | 123 |
| Integrate | 847 | 322 | 59 |
| Simplify | 300 | 191 | 81 |
| Limit | 230 | 144 | 57 |
| NSolve | 126 | 126 | 52 |
| FullSimplify | 255 | 113 | 54 |
| Sum | 236 | 87 | 30 |
| Series | 151 | 74 | 48 |

| Operation and form | Eligible blocks | Known unsupported | Unsupported with usable reference |
| --- | ---: | ---: | ---: |
| Integrate, multiple specifications or options | 300 | 300 | 58 |
| DSolve, system with domain or further arguments | 293 | 293 | 68 |
| DSolve, one relation with domain or further arguments | 237 | 237 | 37 |
| Simplify, with assumptions or options | 189 | 189 | 79 |
| Reduce, one relation | 186 | 186 | 59 |
| Solve, one relation | 468 | 153 | 29 |
| Reduce, one relation over the reals | 133 | 133 | 46 |
| FullSimplify, with assumptions or options | 111 | 111 | 52 |
| Limit, finite point with default direction | 111 | 111 | 41 |
| Solve, one relation over the reals | 87 | 87 | 32 |

Run `just mathematica-corpus rank --output PATH` for the complete table by
operation and form, including counts for translation failures, available
reference answers, and blocks not compared. Reference-backed counts reflect
only the completed part of the capped pass, not a stratified sample.

## Additional local sources

`--source-kind rubi --data PATH` accepts the Open Symbolic Rules Integration
JSON port of Rubi's test fixtures; use the `tests` directory, not the rule
catalog. Of the distributed 72,254 tests, 65,804 could be expressed in the
restricted Wolfram syntax. Original fixture IDs and expected results remain
local and are not substituted for a Wolfram Engine reference.

`--source-kind the-stack --data PATH` accepts a local directory of `.wl`/`.wls`
files or a local JSONL/JSONL.GZ export with repository, path, language, and
content fields. It preserves repository/path/blob IDs, interprets `.m` as
Wolfram only on explicitly Wolfram-labeled rows, and rejects whole files that
mix recognized calls with executable setup. For either source, pass a
separate `--output` path under the local datasets directory to every stage.

The seed-42 Rubi pilot screened 60 fixtures: 43 usable Wolfram answers,
seven evaluation timeouts, one unevaluated expression, and nine driver-level
failures. The comparison had three agreements, 40 translation failures,
and 17 cases without usable references. The comparable subset is too small
to infer an integration success rate. This is a pilot, not a result for
the full Rubi suite.

The local SymPy-filtered The Stack exports produced no eligible Wolfram
calls in either the 312-shard or 144-shard export. This is a missing input,
not evidence about Wolfram coverage within The Stack. The adapter was
checked offline with language-labeled records; a local Wolfram export is
still needed for a real reference pass.

## Offline coverage follow-up

Ranking the checkpoint by successful cached answers gives 861 previously
unsupported blocks. The largest groups are `Reduce` (182), `Solve` (123),
`DSolve` (105), `Simplify` (81), `Integrate` (59), `Limit` (57),
`FullSimplify` (54), `NSolve` (52), and `Series` (48). The answer-only ranking
keeps argument forms separate: for example, default finite limits account
for 41 of the 57 `Limit` blocks, and 39 of the 48 `Series` blocks request
a single expansion point and order.

Offline replay used all 1,205 blocks from the two relevant groups. These
columns describe transport and engine coverage, not new comparisons:

| Prior classification | Comparison ready | No complete engine answer | Outside comparison contract | Unsupported input form |
| --- | ---: | ---: | ---: | ---: |
| Translation failed (344) | 40 | 203 | 58 | 43 |
| Unsupported with a cached answer (861) | 177 | 69 | 14 | 601 |

The adapter now carries relational simplification and equality assumptions
through the native parser and compares predicate results by logical
equivalence. No replay row with a complete answer inside the comparison contract failed
answer serialization. Remaining input failures include symbolic-index
binomial coefficients, unmapped special functions, and nested list-valued
calls. Conditional or unevaluated results are not counted as agreements.

The existing linear-algebra API covers the cached `LinearSolve` examples
(vector and matrix right sides) and the generic `NullSpace` example. Exact
residual checks verified both solve forms, and a nonsingular specialization
verified the empty basis. The three `Eigensystem` examples remain unsupported.
The existing benchmark composition of characteristic polynomial and polynomial
roots still declines the general symbolic `Eigenvalues` example. No Wolfram
calls were made for this follow-up.

### Systems written as vector equations or conjunctions

The `Solve` adapter lowers explicit flat vector equalities componentwise
and flattens lists and conjunctions of equalities. It rejects mismatched
shapes, disjunctions and inequalities rather than dropping constraints.
This uses the existing solver and does not change the native API.

Replaying the same 1,205 rows prepared eight additional comparisons (two
former translation failures and six former unsupported rows). Another 17
rows became valid requests, but the engine did not return complete finite
solution sets for them. None of these results required a new Wolfram call.
