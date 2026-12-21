# Wide integer kernels in 10,000-digit evaluation

Baseline: `8f58b77f`. The `gmp` feature used GMP 6.3.0 through Verin's
existing dynamically linked opt-in backend; the default had no GMP link.
Mathematica numbers below are stored 15.0.0 counters
for the same expressions from the [precision sweep](2026-12-20-numeric-precision-scaling.md).

## Where the constants spend their time

For each constant, 13 cold `sweep` subprocesses measured the binary split,
integer root, and final fixed-grid quotient phase. A temporary timing probe
bucketed arithmetic calls with at least one operand of eight or more
64-bit limbs. A square is a product with the same operand at the call site;
Toom evaluation and interpolation are timed separately from recursive
products. These instrumented times attribute time within the constants, not
retired-instruction counts or a wall-time comparison against Mathematica.

| Median milliseconds | π | e |
| --- | ---: | ---: |
| Split | 1.125 | 0.533 |
| Integer sqrt (inclusive) | 0.267 | — |
| Finish (inclusive) | 0.820 | 0.557 |
| Multiply, excluding explicit square | 1.127 (322 calls) | 0.628 (164) |
| Explicit square | 0.156 (11) | 0.057 (5) |
| Divide | 0.144 (8) | 0.005 (1) |
| Toom evaluation/interpolation probe | 0.203 | 0.111 |

The first three rows are phases. The remaining rows are kernels within the
phases: in particular, the sqrt row includes division and squaring, so
adding it to those rows would count them twice. The finish row includes
reciprocal-Newton products, not just integer division. The most expensive
multiply bucket for each constant was about **520 × 260 limbs**; balanced
products between 58 and 140 limbs recur often. π's last sqrt lift also has
an approximately 521-by-261-limb division. At this precision, better
multiplication matters to both workloads; a faster divide alone would make
little difference to e.

## What GMP buys on the same machine

The integer microbenchmark uses identical operands, independent input seeds,
and seven batches per kernel; the exact product or quotient and remainder
must agree. Input construction and output conversion are outside the
counter. Selected results (retired instructions per product):

| Limbs | Baseline Rust | GMP | Rust / GMP |
| --- | ---: | ---: | ---: |
| 128 × 128 | 293,128 | 60,805 | 4.82× |
| 160 × 160 | 378,339 | 81,531 | 4.64× |
| 256 × 256 | 925,266 | 167,297 | 5.53× |
| 400 × 400 | 1,572,945 | 302,830 | 5.19× |
| 512 × 512 | 2,775,483 | 415,083 | 6.69× |
| 512 × 256 | 1,878,560 | 300,076 | 6.26× |
| 640 × 384 | 2,933,853 | 470,497 | 6.24× |

These Rust microbenchmarks use the general reference `Integer::multiply`
(Karatsuba), not the baseline's extra Toom layer in runtime series; the
full workloads below include that layer. The opt-in `512 / 256`-limb
quotient/remainder dropped from 1.58 M to 0.33 M instructions (4.73×).
GMP is not a pure-Rust forecast: the whole workloads save less than the
isolated arithmetic even when this backend is available.

## Portable changes and paired results

The numerical runtime uses a shared exact wide product in arithmetic. Below
32 limbs it still calls the reference multiplier. Above that, Karatsuba
borrows its input halves and uses differences rather than sums (no extra
carry limb); the base case walks contiguous result windows. The square
kernel computes each off-diagonal product once, doubles their sum, then adds
the diagonals. Toom-3 handles balanced products from 160 limbs; lopsided
products with sufficiently wide short operands use balanced blocks. Dyadic
series splitting sends its wide numerator products through the same kernel;
short denominator products stay on the original path. Square-root lifts use
the specialized square. Substituting reciprocal-Newton quotient/remainder
for digit division in the largest lifts did not pay off: retaining digit
division took 4.9% fewer instructions for π and 9.9% fewer for complex sqrt
at 10,000 digits in the paired experiment. The extracted reference
arithmetic remains unchanged.

| Profiled shape, limbs | Baseline Rust | Tuned Rust | GMP feature build |
| --- | ---: | ---: | ---: |
| Multiply 520 × 260 | 1,905,642 | 1,139,244 | 303,965 |
| Multiply 521 × 261 | 1,952,970 | 1,308,064 | 304,354 |
| Multiply 426 × 131 | 1,035,797 | 709,946 | 188,663 |
| Multiply 88 × 88 | 130,957 | 93,407 | 127,587 (Rust fallback) |
| Square 260 | 936,529 | 402,795 | 173,761 |

Seven interleaved cold pairs per family and rung compared 50, 100, 1,000
and 10,000 digits, including the controls algebraic exp, complex sqrt and
complex power. Each result independently contained a reference computed
with 45 extra decimal digits, with the requested width checked using
exact rational comparisons. GMP has its own seven-pair 10,000-digit run.

| 10,000 digits | Baseline, M instr. | Tuned Rust, M instr. | GMP, M instr. | Mathematica, M instr. | Rust / Mathematica, before → after | Original gap closed by Rust |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| e | 13.12 | 10.83 | 6.75 | 2.47 | 5.31× → 4.38× | 22% |
| π | 27.01 | 22.17 | 13.08 | 5.43 | 4.97× → 4.08× | 22% |
| Algebraic sine | 219.78 | 202.30 | 106.84 | 36.14 | 6.08× → 5.60× | 10% |
| log(2) | 76.41 | 61.16 | 56.02 | 16.61 | 4.60× → 3.68× | 26% |

“Gap closed” is the saved instruction count divided by the original
Verin-minus-Mathematica difference. These results neither account for the
whole gap nor predict the benefit of an NTT: the opt-in run itself is still
about 2.4–3.4× Mathematica on these four families. The profiled sizes favored
improving the middle-sized kernels first.

The public 1-, 4- and 16-limb multiply/square controls differed by zero to
two instructions; the new route is not used there. Cold seeded π counted
4–10% more instructions and seeded e at 1,000 digits counted 5% more;
these calls never reach the changed kernels. Cold median time for π went
from 49–52 µs to 53–55 µs. Warm π changed by −0.3% to +5.3% by
instructions (the largest median time change was 1.25 µs). The 1,000-digit
warm controls were all within 0.4% on the high side by instructions. These
measurements distinguish the short arithmetic from full-call startup;
they do not show that every small end-to-end count is unchanged.

To repeat the kernel measurements, build the `integer_kernels` example in
`verin-benchmarks` with and without `--features verin/gmp`, preserving each
executable. For example, pass `multiply 520 260`; the executable reports
the seven instruction samples and the exact result. Use `wide-multiply`
or `wide-square` for the tuned portable runtime entry, and `divide`
for the signed floor quotient and matching remainder. Use `sweep` with
`warm_up: false` and `repeats: 1` for the cold operation pairs.

The [follow-up](2026-12-21-wide-product-crossovers.md) isolates executable
paging in the cold seeded measurements and compares the later Toom and
transform crossovers.
