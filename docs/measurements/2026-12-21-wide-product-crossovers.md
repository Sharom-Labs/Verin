# Wide product crossovers and seeded constants

This follows the [portable wide kernels](2026-12-21-wide-integer-kernels.md).
All instruction counts below are from paired release builds on arm64 macOS;
these are dispatch measurements, not portable timing guarantees.

## A cold operation does not need cold executable pages

The earlier application sweep charged first-touch executable paging to the
operation. To separate it from arithmetic, take the two original binaries
and alternate a request with and without touching every page of their main
image's `__TEXT`, `__DATA_CONST` and `__DATA` segments before the request.
This keeps the same machine code and does not run an enclosure or initialize
a constant cache. Each side used 17 fresh processes, alternating order;
the exact endpoints matched across all four configurations. Counts subtract
the within-process median empty region.

| Constant, decimal digits | Original, raw | Tuned, raw | Original, pages resident | Tuned, pages resident |
| --- | ---: | ---: | ---: | ---: |
| π, 50 | 117,840 | 123,622 | 31,292 | 31,487 |
| π, 100 | 118,682 | 124,732 | 32,325 | 32,464 |
| π, 1,000 | 120,733 | 133,007 | 40,004 | 40,427 |
| e, 1,000 | 130,289 | 135,056 | 43,726 | 42,924 |

Removing page faults eliminates 96–98% of the apparent π increase and
reverses the increase for e. The old binaries also place the same seed
extraction and its callers at different text addresses. The small remaining
π differences are not evidence of time spent in the new multiplier: none
of the requests uses it. For comparisons of cold operations `sweep` now
preloads its executable before measuring; `warm_up: false` still means no
warm-up call. Set `VERIN_SWEEP_SKIP_PRELOAD=1` to include executable faults
intentionally; do not mix the two modes in a comparison.

The follow-up also removes per-limb bounds checks from the common part of
seed extraction. In 17 fresh process pairs with resident executable pages,
the previous and new medians were 31,492 → 31,401 for 50-digit π,
32,614 → 32,509 for 100-digit π, 39,740 → 39,471 for 1,000-digit π,
and 43,583 → 43,157 for 1,000-digit e. The enclosure endpoints were
identical. A separate seven-pair sweep checked the containment and width
of each enclosure against a high-precision reference. At 10,000 digits
it measured 20.5% fewer instructions for π and 22.3% fewer for e. This is
not a claim of a speedup for every expression: the same sweep measured
0.9–1.5% higher counts for 1,000-digit algebraic sine, complex power, and
complex square root.

## Portable multiplication

One-limb and short products still use the reference path. The portable
quadratic inner loop consumes four limb pairs per iteration before a scalar
tail. With less loop overhead, the Karatsuba base case can cover more
limbs. The middle range keeps Toom-3 and adds a quadratic-by-linear split,
a cubic-by-linear split near 2:1, and Toom-4 for sufficiently balanced
inputs. The interpolation divisions are exact and propagate a carry from
low to high limbs. Neither the extracted multiplier nor the optional GMP
dispatch is replaced.

Kernels were paired at identical operands and exact output limbs were
compared outside the measured region. Isolating cubic-by-linear dispatch
at **520 × 260** costs about 0.80 M instructions versus 0.85 M with the new
base case but without that split. The previous portable path was 1.14 M;
GMP's 0.30 M remains about 2.6× cheaper than the new portable result.
Toom-4 is not uniformly cheaper than Toom-3: at 384 balanced limbs the
paired counts were 0.765 M vs 0.776 M, while at 768 limbs Toom-3 cost
2.30 M vs 2.35 M. Both sizes are well below the previous dispatch's 1.10 M
and 3.02 M.

| Kernel, 64-bit limbs | Previous instructions | New instructions |
| --- | ---: | ---: |
| Multiply 4 × 4 | 1,096 | 1,086 |
| Multiply 16 × 16 | 4,910 | 4,900 |
| Multiply 32 × 32 | 17,545 | 10,335 |
| Multiply 88 × 88 | 92,577 | 63,725 |
| Multiply 426 × 131 | 694,525 | 450,197 |
| Multiply 519 × 260 | 1,280,803 | 799,573 |
| Multiply 520 × 260 | 1,137,631 | 800,319 |
| Multiply 521 × 261 | 1,281,248 | 802,147 |
| Square 260 | 402,848 | 288,784 |

All 52 measured multiply and square cases improved relative to the
previous dispatch. For the unchanged short path, the 1-, 4-, 16- and
31-limb controls on both operations were within 1.5% of the previous
instruction counts and none measured slower.

## Exact transform and padding crossovers

The number-theoretic transform uses the prime `2^64 − 2^32 + 1` and a
power-of-two order. It selects 22–25-bit digits so that even the densest
convolution coefficient is strictly below the prime. Each recovered
residue is therefore the coefficient itself; regrouping the carried
coefficients gives the exact limbs. Squares share a forward transform.
The runtime checks for interruption during transform setup, butterflies,
pointwise multiplication, and reconstruction. Unsupported orders or
shapes stay on the recursive path.

The cutoff depends on both operand width and transform order: near an
order jump padding can almost double the work, so the dispatcher returns
to Toom until the larger transform pays for itself. These pairs compare
identical portable kernels with and without enabling the transform.

| Equal operand limbs | Transform order used | Toom, M instr. | Dispatch, M instr. |
| --- | ---: | ---: | ---: |
| 2,799 | — | 15.66 | 15.67 |
| 2,800 | 16,384 | 15.66 | 13.90 |
| 3,200 | 16,384 | 19.10 | 14.08 |
| 3,201 | — | 19.12 | 19.11 |
| 4,650 | 32,768 | 30.93 | 28.54 |
| 6,400 | 32,768 | 49.33 | 29.34 |
| 6,401 | — | 49.42 | 49.42 |
| 7,550 | 65,536 | 61.59 | 58.88 |
| 8,192 | 65,536 | 70.80 | 59.11 |
| 12,288 | 65,536 | 132.83 | 61.15 |
| 24,577 | 262,144 | 339.28 | 252.71 |
| Square 8,192 | 65,536 | 53.25 | 40.78 |

For example, build the `integer_kernels` example in `verin-benchmarks` and
pass `wide-multiply 520 260` or `wide-multiply 24577 24577 --hex`. For large
products `--hex` prints the exact result without large decimal conversion;
use the same encoding on both sides. The seven per-batch instruction
samples exclude operand generation, warm-up, and printing.
