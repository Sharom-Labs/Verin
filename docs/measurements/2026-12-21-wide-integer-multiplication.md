# Wide integer multiplication

Pure Rust adds a bounded radix-four complex FFT to `Integer::multiply_wide`.
Centered power-of-two digits, an explicit binary64 error budget, and rounding
margin checks protect integer reconstruction. A product that does not meet the
layout or rounding bound is left to the existing exact modular transform or
Toom/Karatsuba code. The squaring path reuses one forward transform. Dispatch
uses separate short-side thresholds by padded order and excludes ratios greater
than 3:2. The FFT is selected on AArch64 and on targets with fused
multiply-add enabled at compile time; other builds keep the previous selector.
The extracted `Integer::multiply` and native GMP route are unchanged.

## Measurement scope

These are arithmetic kernels from exact algebra, not whole operation timings:
a 4×4 Bareiss elimination step, a fraction-free polynomial pseudo-division
step (as used for subresultant sequences), and a fraction-free Gröbner S-pair
coefficient merge, plus a same-object square. No solver, factorization, or
Gröbner engine was modified. Each stage uses the same signed, deterministically
seeded dense operands across variants. Balanced cases use the indicated limb
width; coefficient cases also include widths up to 5/4 of the indicated width.

The compared Rust paths are `multiply_wide` at `854b550b` and with the FFT.
Each case is also run against GMP 6.3.0, using `mpn_mul` or `mpn_sqr` and the
same Rust output normalization. This is a standalone GMP reference, not the
Verin feature's bounded dispatch (which intentionally stops at 8,192 limbs).
Each Rust output vector must match its GMP counterpart exactly before timing.
Generate the operands and compare the output outside the samples. Pair nine
samples per binary, alternate Rust/GMP order, and take the median. Fit slopes
to the log of the measurements against the log of the input widths; they are
finite-range observations, not asymptotic complexity claims. Cap every timed
case with a wall-clock timeout below five seconds.

## Results

Median per arithmetic stage at 17,600 base limbs (baseline Rust / FFT Rust /
GMP, arm64, optimized Rust):

| Stage | Wall time, ms | Retired instructions, millions | FFT / GMP wall |
| --- | ---: | ---: | ---: |
| Bareiss step | 133.73 / 74.03 / 47.74 | 2,238.06 / 1,097.45 / 571.78 | 1.55× |
| Pseudo-division step | 71.18 / 43.72 / 29.78 | 1,375.74 / 691.52 / 427.51 | 1.47× |
| S-pair coefficient merge | 51.90 / 30.27 / 20.20 | 997.03 / 497.02 / 298.26 | 1.50× |
| Same-object square | 4.32 / 2.49 / 1.48 | 85.32 / 44.12 / 21.79 | 1.68× |

Empirical log-log slopes over 2,200, 4,400, 8,800, and 17,600 base limbs:

| Stage | Wall slope: baseline / FFT / GMP | Instruction slope: baseline / FFT / GMP |
| --- | ---: | ---: |
| Bareiss step | 0.81 / 1.11 / 1.14 | 1.17 / 1.05 / 1.10 |
| Pseudo-division step | 0.65 / 1.01 / 1.02 | 1.06 / 1.05 / 1.12 |
| S-pair coefficient merge | 0.74 / 1.09 / 1.11 | 1.09 / 1.06 / 1.12 |
| Same-object square | 0.72 / 1.07 / 1.04 | 1.14 / 1.05 / 1.08 |

FFT Rust is faster than baseline at the largest rung, but still behind GMP.
Its instruction curve is flatter than baseline on these rungs. The baseline's
shallower wall slope does not contradict this: its smaller rungs cost more per
instruction. Compare the wall and instruction results separately, especially
around transform jumps. At 1,100 limbs the square stays on the old path; its
instruction counts agree within 1%.

A separate 100-shape sweep compared full magnitudes with exact
GMP products and squares on both Rust builds. It covered the transform order
jumps, the 3:2 shape boundary, and fallbacks up to 40,960 limbs. Across this
grid the largest increase in retired instructions was under 0.4%; selected
cases reduced instructions by up to 62.5%. All 48 stage runs and 200 individual
grid runs completed within their 4.9-second per-process cap.
