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

Omit the sample seed and count for a full reference pass. References and
results are appendable and resume by post, block, and normalized expression;
identical inputs reuse a reference. Use a fresh output directory under
`datasets/` for a different kernel version or to redo earlier classifications.
The reference pass uses a niced Wolfram kernel, one measurement per distinct
input, a 10-second and 256 MiB per-call bound, and a two-hour invocation cap.
Verin timing is one measured call without a warm-up. Neither timing includes
process startup or result verification. Both are screening measurements, not
stable speed estimates. No source snippets or reference answer strings belong
in the repository; attribution is by Stack Exchange post ID and code-block
number, using the local dump and its CC BY-SA license metadata.

`Agrees` means the restricted answer check decided equality (e.g. exact
numeric solution sets or eigenvalue multisets); for indefinite integrals it
checks the derivative of the difference. `Disagrees` requires the check to
decide inequality. `Unsupported` also includes missing answers or inconclusive
checks. `Translation-failed` indicates that an input or output could not be
represented in the comparison subset. Series order and conditional results
are not yet compared. `rank` orders operations and forms by eligible blocks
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

The two-hour run with Wolfram Engine 15.0 stopped at the shared kernel lock
with results for **829 of 4,506 blocks**. It returned 616 usable answers,
120 unevaluated expressions, 71 Wolfram timeouts, 4 failures, 1 oversized
answer, and 17 driver-level failures without a Wolfram status. Eligibility is
unchanged: **3,677 blocks have no recorded reference from this run**. Waiting behind
gates and other Wolfram jobs counted toward the wall-clock cap. The local
checkpoint can be resumed without repeating those recorded source rows; this was not
a completed full reference pass.

## Ranked coverage gaps

The comparison used the release sweep from `5782986f`. Reusing references
for identical normalized calls let it classify **880 blocks**: 62 agreed,
0 disagreed, 659 were unsupported, and 159 failed translation. Of the 659
unsupported rows, **426 had a usable Wolfram answer**; the other 233
reflect unavailable references, not missing Verin features. The agreement
subset and its speed ratios are not a correctness rate or a speed benchmark.

`rank` counts real blocks, not distinct normalized inputs or all posts that
mention a function. “Known unsupported” combines unsupported input forms
proved by translator preflight over all 4,506 blocks with unsupported
comparison rows that had a usable reference. These overlap and must not be
added together. The count includes comparison limitations, such as unchecked
series orders. Translation failures are separate. An optional `--observed`
file can seed the ranking when only pilot comparison rows are available.

| Operation | Eligible blocks | Known unsupported | Unsupported with usable reference |
| --- | ---: | ---: | ---: |
| Reduce | 556 | 556 | 102 |
| DSolve | 532 | 532 | 34 |
| Solve | 918 | 486 | 61 |
| Integrate | 847 | 322 | 30 |
| Simplify | 300 | 190 | 43 |
| Limit | 230 | 143 | 25 |
| NSolve | 126 | 126 | 25 |
| FullSimplify | 255 | 112 | 19 |
| Sum | 236 | 87 | 19 |
| Series | 151 | 57 | 29 |

| Operation and form | Eligible blocks | Known unsupported | Unsupported with usable reference |
| --- | ---: | ---: | ---: |
| Integrate, multiple specifications or options | 300 | 300 | 30 |
| DSolve, system with domain or further arguments | 293 | 293 | 24 |
| DSolve, one relation with domain or further arguments | 237 | 237 | 10 |
| Simplify, with assumptions or options | 189 | 189 | 42 |
| Reduce, one relation | 186 | 186 | 34 |
| Solve, one relation | 468 | 151 | 16 |
| Reduce, one relation over the reals | 133 | 133 | 28 |
| FullSimplify, with assumptions or options | 111 | 111 | 18 |
| Limit, finite point with default direction | 111 | 111 | 17 |
| Solve, one relation over the reals | 87 | 87 | 16 |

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

The cap-limited seed-42 Rubi screening recorded 37 of 60 requested fixtures:
26 usable Wolfram answers, one evaluation timeout, one unevaluated result,
and nine driver-level failures. The comparison had one agreement, 25
translation failures, and 11 cases without usable references. This is a
pilot, not a result for all Rubi integration tests.

The local SymPy-filtered The Stack exports produced no eligible Wolfram
calls in either the 312-shard or 144-shard export. This is a missing input,
not evidence about Wolfram coverage within The Stack. The adapter was
checked offline with language-labeled records; a local Wolfram export is
still needed for a real reference pass.
