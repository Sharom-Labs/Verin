# Rubi proof queue — 2026-12-17

**Prove the direct formulas as well as the popular reductions.** The first
seven real rules below cover 277 distinct misses, but all seven introduce
residual integrals. The first is a change of variable; at the default scale
1 it would just ask the original question again. Verin skips that identity.
By contrast, `rubi_1_1_3_2_r3_nondegenerate` integrates
`x^(n−1) (a+b x^n)^p` directly, including `x/√(3−x²)` on its guarded
region. It has only five hits. Hits are not estimated new completions.

## What was counted

- The full local `Integration/v1/integration.osr.json` (4,096 rules, SHA-256
  `44af9d0671ebb578536fd9fc00f064bc000c7d8a87da3c8d11e9d1d3e3cdada7`),
  **not** just the 1,803 shipped rules. No changes to OSR data or statuses.
- Every twentieth converted Rubi problem, rows 20, 40, … of 67,683, the
  same 3,384 as [the OSR coverage study](osr.md#coverage). Sample SHA-256
  `2f95bb74e59bce49df0c521c9d8cd73ba8f2c9a10276c61d9af4d65a4a8be5ba`.
- A separate 70-input real-variable benchmark panel: all 22 blocked Rubi
  inputs (Bondarenko, Bronstein, Charlwood), eight FriCAS/SymPy regression
  integrands, 13 manual-integration and control examples, and 27 more
  inputs from the polynomial, Risch, parts, trig and substitution workloads.
  Count inputs, not copies for different methods. This is a screen for
  indefinite integrals, not transforms, definite integrals, or a timing run.
- A **miss** is not complete by `method="rubi"` on `6471d92`, including
  timeouts and even if `auto` succeeded. All symbols real. The baseline
  and post-change runs use the same release-mode harness with a two-second
  budget shared by Rubi, auto and the differentiation check for each row.
  Survey runs separately, so a timeout does not hide a candidate.
- Match every rule on each summand after removing constant factors, using
  the production AC matcher, defaults and 4,096-try budget. Take the first
  admissible binding per rule per summand; count at most once per rule per
  problem. Require reconstruction, independence, real parameters and
  predicates (including splittable disequalities), and no disproved region
  guard. Ignore certification and the integer-only gate. Never build a
  replacement, recurse through residuals or issue a certificate in this mode.
- The fractional queue includes symbolic exponents not proved integral,
  but excludes real counterexamples. The second queue includes **all**
  real counterexamples that hit, including integer matches. A corrected
  variant and its refuted original have distinct ids. Sort by failed hits,
  breaking ties by id. Tables show the top 25 including ties, every
  benchmark miss and every newly proved real rule with hits. “All hits”
  also counts successful problems. The commands below recover the long tail.

## Fractional powers — provisional Verin semantics, not part of OSR

325 rules hit 685 sample misses and five panel misses (1,434 rule-problem
pairs). A dash means no real extension proof here; it says nothing about
integer coverage under OSR v1.

| Rule id without `integration.` | Failed sample | Failed bench | Total failed | All hits | Real proof |
|---|---:|---:|---:|---:|---|
| `rubi_1_1_3_2_r83_nondegenerate` | 159 | 0 | 159 | 159 | `rubi1132r83Nondeg_real` |
| `rubi_1_1_1_3_r26_nondegenerate` | 60 | 0 | 60 | 60 | `rubi1113r26Nondeg_real` |
| `rubi_1_1_1_3_r28_nondegenerate` | 48 | 0 | 48 | 48 | `rubi1113r28Nondeg_real` |
| `rubi_1_1_1_3_r25_nondegenerate` | 42 | 0 | 42 | 42 | `rubi1113r25Nondeg_real` |
| `rubi_1_1_3_5_r30_nondegenerate` | 42 | 0 | 42 | 42 | `rubi1135r30Nondeg_real` |
| `power_binomial_times_linear_nondegenerate` | 37 | 0 | 37 | 37 | `binomPowLinNondeg_real` |
| `split_linear_factor_binomial` | 36 | 0 | 36 | 36 | `splitBinomial_real` |
| `rubi_1_1_1_3_r27_nondegenerate` | 34 | 0 | 34 | 34 | — |
| `linear_times_two_powers_nondegenerate` | 31 | 0 | 31 | 31 | — |
| `rubi_1_1_1_3_r24_nondegenerate` | 30 | 0 | 30 | 30 | — |
| `rubi_1_1_1_3_r30_nondegenerate` | 26 | 0 | 26 | 26 | — |
| `rubi_1_1_3_5_r8_nondegenerate` | 25 | 0 | 25 | 25 | — |
| `release4173_1_1_2_8_r43_nondegenerate` | 22 | 0 | 22 | 22 | — |
| `release4173_1_1_2_8_r112_nondegenerate` | 20 | 0 | 20 | 20 | — |
| `release4173_1_1_2_4_r20` | 17 | 0 | 17 | 17 | — |
| `linear_times_trinomial_power_nondegenerate` | 14 | 1 | 15 | 15 | — |
| `rubi_1_1_1_3_r19_nondegenerate` | 15 | 0 | 15 | 15 | — |
| `rubi_1_1_3_3_r15_nondegenerate` | 15 | 0 | 15 | 15 | — |
| `rubi_1_1_3_5_r31_nondegenerate` | 14 | 0 | 14 | 14 | — |
| `rubi_1_1_3_5_r7_nondegenerate` | 14 | 0 | 14 | 14 | — |
| `rubi_1_1_3_4_r29_order_free` | 13 | 0 | 13 | 13 | — |
| `rubi_1_2_1_2_r67_nondegenerate` | 13 | 0 | 13 | 13 | — |
| `release4173_1_1_2_2_r4` | 12 | 0 | 12 | 12 | — |
| `release4173_1_2_2_2_r16` | 12 | 0 | 12 | 12 | — |
| `rubi_1_1_3_4_r27_order_free` | 12 | 0 | 12 | 12 | — |
| `rubi_1_1_3_4_r28_order_free` | 12 | 0 | 12 | 12 | — |
| `rubi_1_1_3_4_r29_nondegenerate` | 12 | 0 | 12 | 12 | — |
| `rubi_1_1_3_2_r6_nondegenerate` | 6 | 0 | 6 | 6 | `rubi1132r6Nondeg_real` |
| `power_log_binomial_nondegenerate` | 4 | 1 | 5 | 5 | — |
| `release4173_1_1_1_1_r4` | 4 | 1 | 5 | 6 | — |
| `rubi_1_1_3_2_r3_nondegenerate` | 5 | 0 | 5 | 5 | `rubi1132r3Nondeg_real` |
| `linear_power_nondegenerate` | 4 | 0 | 4 | 4 | `linearPowerNondeg_real` |
| `rubi_3_1_2_r5_nondegenerate` | 3 | 1 | 4 | 4 | — |
| `linear_linear_power` | 3 | 0 | 3 | 3 | `linLinPow_real` |
| `quadratic_power_reduction` | 2 | 1 | 3 | 3 | — |
| `power` | 2 | 0 | 2 | 2 | `power_real` |
| `power_log_linear_nondegenerate` | 0 | 1 | 1 | 1 | `powerLogLinearNondeg_real` |
| `rubi_6_7_8_r5` | 0 | 1 | 1 | 1 | — |

Names in the last column are relative to `Verin.Rules.Rubi`. The same
suffix with `_complex` also exists for `power`, `linearPowerNondeg`,
`rubi1132r83Nondeg`, `rubi1132r3Nondeg`, `rubi1132r6Nondeg` and `linLinPow`.
The seventh complex theorem, `rubi312r5Nondeg_complex`, is specifically
for `p = 1`. The real power-log formula and this complex recurrence solve
the same SymPy integral without appealing to the refuted complex record.

Since the search reads OSR's `fractional_powers/1` records, these matches
cite the OSR extension proofs instead. Of the Verin theorems above only
`rubi312r5Nondeg_complex` is still cited, and the others were removed.

**Next:** r27 and r24 for three affine factors; then reduce the linear
factor over the symbolic quadratic and solve the repeated-root branch.
The latter blocks the inverse square root even after the affine branch
has become elementary. Solving a generic branch alone is not completion.

## Remaining algebraic power matches after the completion pass

On the same pinned real sample, the release baseline at `9cc86dc9` leaves
2,859 Rubi misses (including timeouts). A match-only scan of those rows with
the same 4,096-rule catalogue found **413 algebraic misses** with at least
one admissible noninteger match not marked refuted over the reals. Of those,
**234** have at least one match in the real Verin extension list; **179**
have only matches without a real fractional-power proof. The two categories
are about the *bindings*, not the first failed stage of integration. An
existing proof may still lead to an unsolved residual: r83 alone hits 129 of
these algebraic misses, and is a no-op at the default scale.

The highest-volume missing real fractional proofs in this pass are below.
Numbers are distinct problem IDs per rule; a problem may also have a
proved match to another rule. These are not projected new completions.

| Rule id without `integration.` | Algebraic misses |
|---|---:|
| `rubi_1_1_1_3_r24_nondegenerate` | 27 |
| `rubi_1_1_1_3_r27_nondegenerate` | 27 |
| `rubi_1_1_1_3_r30_nondegenerate` | 26 |
| `linear_times_two_powers_nondegenerate` | 23 |
| `release4173_1_1_2_8_r43_nondegenerate` | 21 |
| `release4173_1_1_2_8_r112_nondegenerate` | 20 |
| `rubi_1_1_3_5_r8_nondegenerate` | 17 |
| `release4173_1_1_2_4_r20` | 15 |
| `rubi_1_1_3_5_r31_nondegenerate` | 14 |
| `rubi_1_1_3_5_r7_nondegenerate` | 13 |
| `linear_times_trinomial_power_nondegenerate` | 12 |
| `release4173_1_2_2_2_r16` | 12 |

The matcher may try neutral factors for the already proved real extensions
after ordinary matching fails. This does not lift the integer gate for any
pinned OSR theorem, bypass the real-base guards, or enable any rule listed
above. For example, two affine powers can match an existing three-factor
recurrence with the third exponent zero. Its fractional powers still need
the real Verin theorem and its original domain predicates.

## Whole-claim replay: fractional instances absent from OSR v1

This is a different queue from the integration misses above. In the
3,384-row replay baseline, 118 **complete** answers were labelled “no
replayable real OSR match.” Auditing the actual applied citations found
106 answers with only certified real OSR citations: these are witness
recording/replay gaps (principally discarded parameter branches), not
missing theorems. One constant answer used no rule. The remaining 11
answers used at least one provisional Verin fractional-power theorem
(five also used real OSR rules).

The queue below counts distinct affected sample IDs per rule. A row may
use more than one rule. All six pinned rules already have certified real
**integer-instance** OSR theorems; the missing statement is the guarded
real **fractional-instance** theorem. Verin's local proofs can be replayed
separately; they do not promote or change any pinned OSR theorem. The
counts measure the need for those statements, not predicted new whole
proofs.

| Rule id without `integration.` | Fractional rows | Proof needed in OSR |
|---|---:|---|
| `rubi_1_1_3_2_r3_nondegenerate` | 6 | Direct binomial power, with positive fractional bases and nonzero resonance divisor |
| `linear_power_nondegenerate` | 2 | Direct affine power on its real branch |
| `power` | 2 | Direct power on the positive ray, excluding exponent −1 |
| `linear_linear_power` | 1 | Two affine powers under resonance and the appropriate domain for each base |
| `rubi_1_1_1_3_r26_nondegenerate` | 1 | Three affine powers with a certified residual on its own domain |
| `rubi_1_1_1_3_r28_nondegenerate` | 1 | Three affine powers with a certified residual and nonzero divisor |

## Real counterexamples — do not enable

691 refuted rules hit 1,095 sample misses and six panel misses (2,812
pairs); another 49 hit only successes. As above, the order prioritizes
misses, with the raw frequency in the last column.

The unstrengthened r83 divides by a scale that can vanish. Its proved
variant adds `c ≠ 0`; a symbolic scale still needs a zero case. Plan
repairs by inspecting counterexamples, not by treating the frequency of
an unsound match as evidence. No counterexample is accepted by the engine.

| Rule id without `integration.` | Failed sample | Failed bench | Total failed | All hits |
|---|---:|---:|---:|---:|
| `rubi_1_1_3_2_r83` | 177 | 0 | 177 | 215 |
| `release4173_1_1_1_3_r29` | 70 | 0 | 70 | 90 |
| `rubi_1_1_1_3_r26` | 70 | 0 | 70 | 90 |
| `release4173_1_1_1_3_r31` | 56 | 0 | 56 | 70 |
| `rubi_1_1_1_3_r28` | 56 | 0 | 56 | 70 |
| `rubi_1_1_3_5_r30` | 55 | 0 | 55 | 81 |
| `rubi_1_1_1_3_r25` | 51 | 0 | 51 | 67 |
| `power_binomial_times_linear` | 48 | 0 | 48 | 54 |
| `release4173_1_1_3_4_r19` | 48 | 0 | 48 | 54 |
| `release4173_1_2_1_3_r57` | 45 | 0 | 45 | 47 |
| `rubi_1_1_1_3_r27` | 44 | 0 | 44 | 64 |
| `linear_times_two_powers` | 40 | 0 | 40 | 51 |
| `rubi_1_1_1_3_r30` | 38 | 0 | 38 | 61 |
| `release4173_1_1_1_3_r27` | 36 | 0 | 36 | 47 |
| `rubi_1_1_1_3_r24` | 36 | 0 | 36 | 47 |
| `rubi_1_1_3_5_r8` | 33 | 0 | 33 | 42 |
| `release4173_1_2_1_3_r55` | 26 | 0 | 26 | 26 |
| `rubi_1_1_3_5_r7` | 25 | 0 | 25 | 35 |
| `release4173_1_1_2_8_r43` | 22 | 0 | 22 | 24 |
| `rubi_1_1_3_5_r31` | 21 | 0 | 21 | 35 |
| `release4173_1_1_2_8_r112` | 20 | 0 | 20 | 22 |
| `rubi_5_1_6_r3` | 19 | 0 | 19 | 21 |
| `release4173_1_2_1_2_r68` | 17 | 1 | 18 | 19 |
| `linear_times_trinomial_power` | 16 | 1 | 17 | 18 |
| `rubi_1_1_1_3_r19` | 17 | 0 | 17 | 26 |
| `rubi_1_1_3_3_r15` | 17 | 0 | 17 | 26 |
| `rubi_7_1_6_r2` | 17 | 0 | 17 | 19 |
| `rubi_3_1_2_r10` | 9 | 1 | 10 | 14 |
| `rubi_3_1_2_r11` | 9 | 1 | 10 | 14 |
| `rubi_3_3_r2` | 9 | 1 | 10 | 15 |
| `linear_power` | 4 | 3 | 7 | 14 |
| `release4173_1_1_1_1_r23` | 4 | 3 | 7 | 14 |
| `power_log_binomial` | 4 | 1 | 5 | 8 |
| `release4173_3_4_r10` | 4 | 1 | 5 | 8 |
| `release4173_3_1_2_r5` | 3 | 1 | 4 | 7 |
| `rubi_3_1_2_r5` | 3 | 1 | 4 | 7 |
| `constant_times_linear` | 0 | 3 | 3 | 5 |
| `power_log_linear` | 0 | 1 | 1 | 4 |
| `rubi_5_1_6_r37` | 0 | 1 | 1 | 1 |

## Coverage on the same inputs

| 3,384 Rubi problems | Before | With Verin proofs | Change |
|---|---:|---:|---:|
| Rubi complete | 212 | 220 | +8 |
| Auto complete | 337 | 343 | +6 |
| Either | 345 | 351 | +6 |
| Rubi only | 8 | 8 | 0 |
| Rubi: exact derivative | 97 | 101 | +4 |
| Rubi: numerical check | 114 | 118 | +4 |
| Rubi: inconclusive | 1 | 1 | 0 |
| Refuted | 0 | 0 | 0 |
| Timed out | 94 | 96 | +2 |

No previously complete answer was lost by either method. Five previous
misses in the three-affine-factor family timed out; three previous timeouts
returned incomplete. The extra search has a cost. The eight new Rubi
answers are Apostol #149, 1.1.1.2 #34, #380 and #1968, 1.1.3.2 #529,
#1049 and #1409, and 1.3.2 #703. The 159 scaling matches do **not** yield
159 more solutions. Many lack a primitive for the transformed problem.

On the 70-input panel Rubi improves from 9 to 10 and auto from 33 to 34,
with no refutations. The new answer is `x^(4/3) log x`, with primitive
`3 x^(7/3) log(x)/7 − 9 x^(7/3)/49`. Both the real and complex instances
pass exact differentiation. `just bench --only 26930 --baselines never`
measured 605,729 instructions (three processes, nine repeats each) against
977,188,029 in the stored symrs reference: **1,613× fewer instructions**.
This is a corpus comparison, not a like-for-like speedup: Verin times the
indefinite integral, while the source test also runs `heurisch` and a
definite integral. Wall timing was withheld on the busy machine.

## Reproduction

Use absolute paths. `VERIN_RUBI_PROBLEMS` names a TSV with no header:
problem id, space-separated parameter names (empty if none), Verin input.
Run coverage on the baseline and again with the extension. Run the survey
only on the new checkout. Repeat with the benchmark panel as the TSV.

```sh
export CARGO_BUILD_JOBS=2 LEAN_NUM_THREADS=2 VERIN_RUBI_SECONDS=2
export VERIN_RUBI_PROBLEMS=/path/to/sample.tsv
export VERIN_RUBI_CATALOGUE=/path/to/Integration/v1/integration.osr.json
cargo test --release -p verin-integration --test integration coverage_on_rubi_problems -- --ignored --nocapture > coverage.txt
cargo test --release -p verin-integration --test integration survey_on_rubi_problems -- --ignored --nocapture > survey.txt
```

For the full rankings, pass alternating **baseline** coverage and survey
filenames to this Python snippet. Each `hit` row carries the problem id,
rule id, fractional flag and real counterexample flag, in that order.

```python
from collections import Counter
import sys

fractional, refuted = Counter(), Counter()
args = iter(sys.argv[1:])
for coverage, survey in zip(args, args, strict=True):
    status = {r[0]: r[1] for line in open(coverage, encoding="utf-8")
              if len(r := line.split("\t")) >= 7}
    for line in open(survey, encoding="utf-8"):
        if line.startswith("hit\t"):
            _, problem, rule, extended, false_real = line.rstrip().split("\t")
            if status[problem] != "true":
                if false_real == "true":
                    refuted[rule] += 1
                elif extended == "true":
                    fractional[rule] += 1
for counts in (fractional, refuted):
    for rule in sorted(counts, key=lambda r: (-counts[r], r)):
        print(counts[rule], rule)
    print()
```
