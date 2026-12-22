# Wide integer multiplication

Pure Rust adds a bounded radix-four complex FFT to `Integer::multiply_wide`.
Centered power-of-two digits, an explicit binary64 error budget, and rounding
margin checks protect integer reconstruction. A product that does not meet the
layout or rounding bound is left to the existing exact modular transform or
Toom/Karatsuba code. The squaring path reuses one forward transform. Dispatch
uses separate short-side thresholds by padded order and excludes ratios greater
than 3:2; targets without hardware fused multiply-add keep the previous
selector. The extracted `Integer::multiply` and native GMP route are unchanged.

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
