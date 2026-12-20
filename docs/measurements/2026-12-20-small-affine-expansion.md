# Direct expansion of short affine products

A product of two short sums of finite scalar symbols and small integer constants can be distributed directly. Ordinary scalar construction collects duplicate monomials and folds the integer coefficients. This avoids the polynomial generator and conversion round trip for at most sixteen term products. Custom arithmetic, non-finite symbols, and other inputs keep the general path.

Three alternating release rounds with three measured samples after warm-up, result cache disabled. Each run produced the full expected final polynomial. The stored Wolfram Engine 15.0.0 comparison used the same loop and includes input construction as well as expansion.

| Calls | Before wall (ms) | After wall (ms) | Mathematica wall (ms) | Before instructions | After instructions | After / Mathematica instructions |
|---:|---:|---:|---:|---:|---:|---:|
| 1,000 | 4.289 | 2.420 | 3.938 | 58,078,544 | 31,342,755 | 0.552× |
| 10,000 | 44.536 | 26.788 | 38.513 | 532,010,528 | 301,103,313 | 0.528× |
| 100,000 | 491.178 | 308.089 | 393.756 | 5,303,131,501 | 3,004,919,016 | 0.528× |

The 100,000-call clock fell 37%; the slowest candidate sample (333.061 ms) was faster than the fastest stored Mathematica sample (369.079 ms). The cancellation, dense expansion, and series controls changed by less than 2% in median wall time, with matching results.

Targeted verification: 123 regular and nine slow tests in `verin-algebra`, plus Clippy for that crate and its targets. The distribution test includes shared symbols, different constants, and repeated monomials.
