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

## Coverage by form

`rank` now counts the operation and argument form required by each real
snippet. The `known_unsupported` count is the union of unsupported argument
forms established by translator preflight and compared rows with a usable
Wolfram reference that the comparison could not support. A Wolfram failure
by itself is not a Verin coverage gap. `not_compared` includes every snippet
for which there is no comparison row; translation failures are separate.
An existing pilot results file can be included with `--observed` while new
references are being collected.

| Stack Exchange operation | Eligible blocks | Known unsupported | Translation failures in preflight |
| --- | ---: | ---: | ---: |
| Reduce | 556 | 556 | 0 |
| DSolve | 532 | 532 | 0 |
| Solve | 918 | 484 | 46 |
| Integrate | 847 | 322 | 80 |
| Simplify | 300 | 189 | 44 |
| Limit | 230 | 143 | 35 |
| NSolve | 126 | 126 | 0 |
| FullSimplify | 255 | 111 | 90 |
| Sum | 236 | 87 | 59 |

These counts come from preflight on the full extraction plus the pilot, not
from a completed full Wolfram reference pass. The JSON ranking also gives
form-level counts, such as Solve with a domain or system of relations,
Simplify with assumptions, and Limit with an explicit direction.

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
