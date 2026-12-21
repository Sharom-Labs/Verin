# Wide constant scaling: reciprocal and square-root lifts

This is a follow-up to the [kernel attribution](2026-12-21-wide-integer-kernels.md)
and [portable multiplier crossovers](2026-12-21-wide-product-crossovers.md).
The Verin baseline is `697b74d7`; the final build includes main through
`32f746b0`. Both builds use the default pure-Rust backend, without GMP.

## Where the instructions go

A separate counter probe ran the series kernels directly at 33,244 and
93,038 input bits (rounded to the next cache grid, approximately 10,000
and 28,000 decimal digits). It times each phase inclusively; these are
not end-to-end measurements. In millions of retired instructions:

| Constant | Input bits | Exact split, before → after | Square root | Final quotient or block quotients |
| --- | ---: | ---: | ---: | ---: |
| π | 33,244 | 9.56 → 9.58 | 3.08 → 1.86 | 4.93 → 3.55 |
| π | 93,038 | 43.65 → 43.76 | 19.49 → 8.29 | 23.04 → 16.30 |
| e | 33,244 | 4.36 → 4.43 | — | 3.43 → 2.47 |
| e | 93,038 | 17.19 → 17.14 | — | 15.55 → 11.01 |
| log(2) | 33,244 | 35.22 → 25.24 | — | 14.46 → 10.94 |
| log(2) | 93,038 | 146.73 → 113.09 | — | 65.00 → 48.04 |

Multiplication-heavy exact splitting is the largest phase for all three;
reciprocal refinements add more wide products outside it. On the larger
π case the divisions inside the root accounted for 16.72 M of its 19.49 M
instructions, so root division was worth fixing but was not the main
cost of the constant. In the reciprocal odd split, canceling small prime
powers saved multiplication instructions but made the split slower
overall. Packed leaves reduced the inclusive split cost instead.

## Changes

- The fixed-grid quotient refines the **quotient**, rather than computing
  a full-width reciprocal and multiplying it by the numerator. One
  half-width reciprocal supplies the leading quotient and converts the
  small residual into its correction. The estimate still costs less than
  two grid units. Exact quotient callers still check the remainder and
  fall back if it does not verify.
- A shared high-product kernel omits terms whose total contribution is
  bounded below a guard limb. It is for bounded fixed-grid results, not
  exact integer products. Wide square-root lifts use exact block division:
  two half-width quotient digits and multiplications replace a full-width
  digit-division loop, with exact remainder corrections.
- Chudnovsky combines its split ratio and short dyadic square root on a
  guarded grid; it no longer constructs a double-width quotient numerator
  or computes the final root remainder that the enclosure does not need.
  Reciprocal odd series used by real logarithms and arctangents pack
  exact split leaves into signed word pairs. This cuts the number of
  multiprecision products, allocations, and split nodes without changing
  the sum or its tail bound.

## Comparison method

The operands are `pi`, `E`, and `log(2)` through the release `sweep`
example’s `numeric` operation, and `N[Pi,d]`, `N[E,d]`, and `N[Log[2],d]`
in Wolfram Engine 15.0.0. The runs exclude parsing and rendering. Verin
samples use two runs of seven fresh processes per cell, alternating baseline and
candidate order, with the instruction-counter floor removed. Mathematica
samples are medians of five fresh kernels using the harness's operation
timer and `ClearSystemCache[]`. Both sides run at the same nice value;
wall time is secondary at these sub-millisecond to millisecond durations.
For every Verin sample, exact rational comparisons check the enclosure
width and containment of the Mathematica result refined by 45 digits.
The independent series-bound tests separately check enclosure correctness.

Slopes fit `log(cost)` against `log(requested digits)` by least squares
for 10,000, 14,000, 20,000 and 28,000 digits. They describe that interval,
not asymptotic complexity. The cold-cache contract is important: warm
constant hits do not run the arithmetic being measured.

## Results

Median retired instructions in millions. Each row uses the same requested
precision and expression on all sides.

| Constant | Digits | Baseline | New Rust | Mathematica | Rust reduction | New Rust / Mathematica |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| π | 10,000 | 17.39 | 15.10 | 5.43 | 13.2% | 2.78× |
| π | 14,000 | 29.80 | 24.98 | 8.68 | 16.2% | 2.88× |
| π | 20,000 | 51.51 | 42.30 | 14.49 | 17.9% | 2.92× |
| π | 28,000 | 88.16 | 70.42 | 23.51 | 20.1% | 3.00× |
| e | 10,000 | 8.39 | 7.56 | 2.56 | 9.9% | 2.95× |
| e | 14,000 | 13.45 | 11.74 | 4.06 | 12.7% | 2.89× |
| e | 20,000 | 22.25 | 19.70 | 6.48 | 11.5% | 3.04× |
| e | 28,000 | 36.33 | 31.98 | 9.97 | 12.0% | 3.21× |
| log(2) | 10,000 | 48.75 | 40.48 | 16.69 | 17.0% | 2.42× |
| log(2) | 14,000 | 82.77 | 65.88 | 26.16 | 20.4% | 2.52× |
| log(2) | 20,000 | 136.15 | 115.44 | 44.18 | 15.2% | 2.61× |
| log(2) | 28,000 | 231.23 | 192.41 | 70.11 | 16.8% | 2.74× |

Slopes are listed in the same baseline / new Rust / Mathematica order.

| Constant | Instruction slopes | Wall-time slopes |
| --- | --- | --- |
| π | 1.57 / 1.49 / 1.43 | 1.56 / 1.51 / 1.24 |
| e | 1.42 / 1.41 / 1.32 | 1.46 / 1.42 / 1.15 |
| log(2) | 1.50 / 1.52 / 1.40 | 1.59 / 1.61 / 1.29 |

For the numerical controls, instruction counts at the two endpoints
(in millions; baseline → new Rust) were:

- atan(1/7): 172.29 → 171.95, then 934.42 → 932.52.
- complex sqrt: 8.84 → 8.34, then 45.71 → 37.13.

The controls use five pairs per precision. The retained paths lower
instruction counts for all three constants at every tested precision;
they do not reach Mathematica's speed or instruction scaling. At 28,000
digits the remaining instruction gap is 2.74× to 3.21×. The fitted slope
for log(2) is slightly steeper even than before, despite its lower count
on every rung. These are finite-range measurements affected by kernel
crossovers, not a claim about asymptotic complexity.

## Exact division control

The release `integer_kernels` example runs `divide` and `wide-divide`
on identical inputs, excluding operand setup and output conversion. The
quotient and remainder agreed exactly at all four sizes. Figures are
median retired instructions per division over seven batches.

| Dividend / divisor limbs | Digit division | Block division |
| --- | ---: | ---: |
| 260 / 130 | 427,931 | 360,112 |
| 521 / 261 | 1,634,698 | 955,594 |
| 1,000 / 500 | 5,885,500 | 2,676,079 |
| 1,455 / 725 | 12,378,121 | 4,775,764 |

For example, build `cargo build --release -p verin-benchmarks --example
integer_kernels` and run `target/release/examples/integer_kernels
wide-divide 521 261 --hex`. Then run `divide` with the same operands. For
an end-to-end Verin sample, pass a JSON request with `operation: "numeric"`,
`expressions: ["pi"]`, `digits: 10000`, `repeats: 1`, and `warm_up: false`
to the release `sweep` example. Start a new process for each sample.
