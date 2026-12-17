# Enclosure speed (2026-12-17)

The guaranteed enclosures of `crates/elementary-functions/src/enclosure/`
(the `"enclosure"` registry property the box checker calls) were its
bottleneck: about 0.2 to 0.8 ms a call in test builds. Retired instructions
per call (macOS, Apple Silicon, `proc_pid_rusage`), median of five rounds,
through the registry hook exactly as the checker calls it:

- **before**: `ef1b204` (branch point of `enclosure-speed`);
- **after**: branch `enclosure-speed` (this change).

Reproduce with `cargo run [--release] -p cedar-elementary-functions --example
enclosure_cost` (the example was added first and run on both). Arguments are
rationals rounded to balls at the precision plus 32 bits, as the checker's
sample points are; successive calls alternate two roundings of the point so
that no call reuses the previous result. Wall times are single-machine,
single-run figures under the usual background load; the instruction counts
are the comparison.

## Where the time went (before)

A sampling profile (`samply`) of `sin(7/3)` at 64 bits in release: 54% in
`malloc`/`free`, 64% inclusive in `Scaled::round` (every ball operation
rounds its midpoint and several radius terms, each allocating), 44% in
recomputing `π` (Machin, in ball arithmetic, on every call) and 55% in the
Taylor series (ball operations per term). `log` recomputed `log 2` the same
way; `exp` was cheaper only because it needs no constant. So: constants
recomputed per call, and a few hundred ball operations per call at roughly
10,000 to 50,000 instructions each.

## What changed

- **Cached constants** (`constants.rs`): `π`, `log 2`, and `atan(j/8)` for
  `j = 1..7` are computed once per process as fixed-point integers at a scale
  of at least 128 bits (at least doubling on each larger request), within 2
  units; a request at a lower scale truncates the stored value (within 3
  units). Thread-safe with a `Mutex<Option<_>>` per constant; computed outside
  the lock, keeping the more precise result.
- **Fixed-point series with counted error bounds** (`exponential.rs`,
  `logarithm.rs`, `trigonometric.rs`, `inverse_tangent.rs`): each series runs
  on integers at a working scale `w`; every operation truncates once (within
  one unit), the error is counted in units of `2^-w` next to each loop (the
  analysis is in the doc comments), and the value and bound become a `Ball`
  only at the end. The argument's radius enters through a derivative bound
  (`exp`: `exp(m)(r + r²)`; `log`: `r/(m - r)`; `sin`, `cos`, `atan`: `r`).
- **Allocation-free inner loops** (`limbs.rs`): the terms live in fixed-length
  limb vectors updated in place (signs kept out of the loops: positive and
  negative terms go to separate sums). A result that would not fit is refused
  rather than truncated, so a sizing mistake can cost a `PrecisionNotReached`,
  never soundness.
- **Reductions**: `exp` uses `x = k log 2 + t`, `|t| < 1/2`, `√w/2` halvings, and
  exact scaling by `2^k`; `log` reduces to `[3/4, 3/2)` (unchanged); `atan`
  uses the cached `atan(j/8)` and `|v| <= 1/16`; `sin` and `cos` share one
  series of `t^k/k!`.
- **Reuse**: `sinh` from `1/exp` instead of a second `exp`; the latest
  `(sin z, cos z)` pair is kept per thread (the checker asks for `sin z` and
  then `cos z`, or `tan z`, of the same box).

## Instructions per call, release

| call | 64 bits before | after | 128 bits before | after | 256 bits before | after |
|---|---:|---:|---:|---:|---:|---:|
| `pi` | 1,490,886 | 5,559 | 2,528,839 | 4,532 | 4,613,546 | 3,962 |
| `E` | 665,551 | 26,691 | 978,710 | 27,696 | 1,608,813 | 42,210 |
| `exp(7/3)` | 1,002,860 | 47,519 | 1,523,636 | 49,718 | 2,546,842 | 64,676 |
| `exp(-61/3)` | 1,153,967 | 45,026 | 1,715,614 | 48,173 | 2,751,654 | 64,723 |
| `log(7/3)` | 3,323,225 | 54,760 | 5,554,095 | 64,338 | 10,102,501 | 92,177 |
| `log(1000/3)` | 3,749,537 | 56,291 | 6,300,198 | 69,512 | 11,354,439 | 108,735 |
| `sin(7/3)` | 4,499,600 | 43,465 | 6,825,571 | 55,668 | 11,218,728 | 89,081 |
| `cos(7/3)` | 4,475,634 | 43,460 | 6,825,276 | 55,663 | 11,218,833 | 89,076 |
| `tan(7/3)` | 4,523,609 | 91,010 | 6,873,654 | 103,395 | 11,270,530 | 139,334 |
| `sin(301/3)` | 3,928,382 | 38,675 | 6,005,798 | 48,728 | 9,989,484 | 73,827 |
| `exp(1/3+2i/3)` | 5,171,116 | 140,164 | 8,066,478 | 159,205 | 13,489,376 | 212,951 |
| `sin(1/3+2i/3)` | 5,851,450 | 257,910 | 9,160,337 | 283,677 | 15,302,132 | 332,207 |
| `log(-1+i/3)` | 3,650,973 | 183,646 | 5,631,200 | 204,864 | 9,481,560 | 253,219 |

## Instructions per call, test build (dev profile)

The engine crates compile at opt-level 0 in test builds (only
`cedar-arithmetic` is at opt-level 2), so the fixed-point loops gain less here.

| call | 64 bits before | after | 128 bits before | after | 256 bits before | after |
|---|---:|---:|---:|---:|---:|---:|
| `pi` | 1,707,830 | 11,364 | 2,743,739 | 10,364 | 4,973,365 | 10,274 |
| `E` | 726,338 | 72,786 | 1,052,950 | 112,746 | 1,725,178 | 236,564 |
| `exp(7/3)` | 1,084,188 | 104,916 | 1,631,758 | 139,414 | 2,719,168 | 266,410 |
| `exp(-61/3)` | 1,247,618 | 104,178 | 1,837,631 | 134,667 | 2,929,942 | 260,288 |
| `log(7/3)` | 3,553,566 | 117,599 | 5,955,617 | 163,706 | 10,807,706 | 361,461 |
| `log(1000/3)` | 4,006,707 | 135,613 | 6,752,099 | 204,285 | 12,145,825 | 483,654 |
| `sin(7/3)` | 4,829,607 | 128,226 | 7,337,319 | 203,202 | 12,033,112 | 470,640 |
| `cos(7/3)` | 4,861,350 | 128,227 | 7,338,628 | 203,204 | 12,033,055 | 470,641 |
| `tan(7/3)` | 4,871,232 | 191,471 | 7,387,525 | 255,284 | 12,087,345 | 525,301 |
| `sin(301/3)` | 4,231,591 | 104,440 | 6,449,796 | 161,090 | 10,753,350 | 360,226 |
| `exp(1/3+2i/3)` | 5,558,558 | 284,281 | 8,646,534 | 389,124 | 14,443,715 | 783,658 |
| `sin(1/3+2i/3)` | 6,283,045 | 392,441 | 9,809,203 | 501,426 | 16,365,723 | 843,530 |
| `log(-1+i/3)` | 3,931,607 | 279,519 | 6,042,577 | 378,221 | 10,160,968 | 696,230 |

Microseconds per call, test build (same runs):

| call | 64 bits before | after | 128 bits before | after | 256 bits before | after |
|---|---:|---:|---:|---:|---:|---:|
| `exp(7/3)` | 60.2 | 6.8 | 92.1 | 9.0 | 160.0 | 16.2 |
| `log(7/3)` | 199.0 | 7.2 | 348.5 | 10.4 | 649.7 | 22.5 |
| `sin(7/3)` | 269.5 | 8.8 | 419.1 | 13.1 | 705.6 | 29.1 |
| `tan(7/3)` | 271.7 | 12.0 | 420.1 | 16.0 | 709.9 | 32.7 |
| `exp(1/3+2i/3)` | 310.8 | 17.7 | 506.0 | 24.6 | 834.8 | 48.2 |
| `sin(1/3+2i/3)` | 351.0 | 24.4 | 571.5 | 30.7 | 947.2 | 51.9 |
| `log(-1+i/3)` | 219.6 | 16.8 | 353.7 | 23.7 | 599.5 | 43.8 |

## Constant warm-up (test build)

Instructions of the first call in a process that fills each cache:

| constant filled | 64-bit request | 128-bit request | 256-bit request |
|---|---:|---:|---:|
| `π` (first `pi` call) | 442,538 | 325,500 | 943,540 |
| `log 2` (first `E` call) | 113,373 | 298,009 | 935,823 |
| `atan(j/8)` for one `j` (first complex `log`) | 117,163 | 290,631 | 864,612 |

Before, every call paid about this much or more (`π` alone was 1.7 million
instructions at 64 bits).

## Accuracy

Real results carry about 15 to 18 bits more than asked (`exp` relative,
`sin`, `cos`, `atan`, `log` absolute, with extra working bits near `log 1`,
`sin 0`, and `atan 0` so those stay relatively accurate); complex results
still combine the real ones with ball operations at the requested precision
(about `2^-precision`). All stay narrower than the documented
`2^-(precision - 8)`; the stored 60-digit references pass at 48 and 128 bits.

New seeded sweeps (`tests/elementary-functions/enclosure/sweep.rs`, slow
tier) compare 581 random boxes (real and complex; exact, narrow, and wide
radii; precisions 16 to 200) against the previous ball-arithmetic code kept
as an independent reference (`enclosure/reference.rs`), refined until each
reference box lies inside the enclosure or outside it. All lie inside. The
same sweep with every radius shrunk by `2^20` is caught at 196 of 196
points, and deliberately weakened bounds (the `sin` error set to one unit;
`exp` without its radius term) fail it.

## Tests moved out of the slow tier

Regular tier now (calibrated medians in the slow-tier run, 1 ms budget):

| test | median |
|---|---:|
| `elementary-functions::properties::rules_are_sound_at_one_point` | 0.13 ms |
| `checking::checkers::enclosures::symbol_free_claims_decided_by_boxes_are_only_numerically_checked` | 0.14 ms |
| `checking::checkers::rules::a_table_value_step_is_numerically_checked` | 0.15 ms |
| `checking::checkers::enclosures::wrong_identities_are_refuted_with_a_counterexample` | 0.27 ms |
| `checking::checkers::rules::wrong_rule_steps_are_refuted` | 0.65 ms |

Still slow (enclosures are no longer most of their time; the rest is the
checker's own box arithmetic and evaluation):
`functions_contain_references` 0.94 ms (too close to the budget),
`the_logarithm_of_a_product_is_refuted_off_the_positive_reals` 1.2 ms,
`guards_are_decided_by_boxes` 1.6 ms, `irrational_powers_are_principal_boxes`
1.9 ms, `identities_hold_at_overlapping_boxes` 2.0 ms (2.75 to 2.0),
`citations::rules_cite_known_theorems` 3.9 ms (was 939 million instructions
for the whole test process before, 98 million after), and the sweeps.
