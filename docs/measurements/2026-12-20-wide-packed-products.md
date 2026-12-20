# Wide coefficients in packed polynomial products

Products of machine-sized coefficients can have sums that do not fit a signed 128-bit integer. The bounded packed-band path used to reject such products and fall back to heap and arbitrary-precision accumulation. It now uses an inline three-limb signed accumulator when the narrower bound does not apply. A product of two `i64` values has magnitude at most `2^126`, and a destination has at most one contribution per term on the shorter side, so even the sum of absolute products fits 192 bits. The engine still reserves scratch space according to its actual size; inputs whose coefficients do not fit `i64` keep the existing fallback.

## Fateman expansion

Release with result cache disabled. The recorded operation assumes the two input polynomials are already expanded; input setup, output formatting and exact fingerprint evaluation are outside the measured region. Verin used exact integer evaluation of each expanded result and independently evaluated the original input powers at the same point. The two results agreed in every run. Mathematica 15.0.0 readings come from the stored comparison; the size-30 Mathematica call finished, but its earlier Verin counterpart timed out, so this is not a previously checked pair.

| Size | Narrow packed bands ms | Wide-capable packed bands ms | Wide-capable Verin instructions | Mathematica ms | Mathematica instructions | Instruction ratio |
|---:|---:|---:|---:|---:|---:|---:|
| 20 | 795.061 | 864.255 | 11,547,486,514 | 4,313.845 | 84,042,038,681 | 0.137× |
| 25 | 3,727.958 | 4,284.691 | 55,173,138,570 | 16,750.443 | 382,550,708,969 | 0.144× |
| 30 | >145,000 (process cap) | 17,716.503 | 234,737,315,868 | 54,990.241 | 1,310,922,252,496 | 0.179× |

Size 30 uses the median of three checked runs; the two smaller sizes use a single cold observation per implementation. Instructions subtract the median counter-read floor. A timing-only recheck at size 30 took 16,668.545 ms; main without packed bands (`47bcdbb4`) also exceeded the 145 s cap with verification disabled. Sizes 35 and 40 have no completed stored Mathematica times. The smaller cases' instruction variation is below 1%; the separate single clock observations there are not enough to establish a slowdown.

The public product test compares spaced, signed grids against independent schoolbook multiplication on one, two and four workers, including coefficients exceeding signed 128 bits in both directions and exact cancellations. Scoped checks: 256 regular and 46 slow tests across `verin-polynomials` and `verin-algebra`, and Clippy on `verin-polynomials` and its targets.
