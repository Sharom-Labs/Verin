# Numbers

Approved 2026-12-16.

## Layers

- **Exact:** `Integer`, `Rational`. `exact("0.1")` is 1/10.
- **`Float`:** Verin's own correctly rounded floating point (MPFR semantics),
  built on the guaranteed layer. The mpmath port in symrs is an algorithm
  reference only.
- **`Approximation`:** a number known to guaranteed digits. `.enclosure` gives
  a real interval or complex rectangle with exact endpoints, guaranteed to
  contain the true value. Prose says "guaranteed digits".

The words "certified" and "certificate" are reserved for formal, re-checkable
proofs (Lean). Numeric guarantees use "guaranteed".

## Correct rounding

A correctly rounded result is the exact result rounded once to the target
precision. Results are reproducible bit for bit on every machine, testable
against MPFR, and provable. Transcendental functions are computed as balls,
with precision raised until the whole ball rounds to one value; exact cases
such as `exp(0)` are recognized first.

## Precision and rounding

- `bits=` is accepted everywhere `digits=` is (`Float`, `numeric`,
  `settings`); giving both is an error.
- `settings(rounding=...)` takes `"nearest"` (ties to even, the default),
  `"toward_zero"`, `"toward_positive_infinity"`, or
  `"toward_negative_infinity"`. Rounding affects `Float` arithmetic only;
  an `Approximation` stays guaranteed whatever the mode.
- `PrecisionNotReached` (formerly `NotCertified`) is raised when the requested
  guaranteed digits can't be reached. `Float` and `numeric` accept requests
  up to 100,000 bits (30,102 significant decimal digits), the working limit
  of the elementary enclosure kernels. At or near that ceiling a particular
  evaluation may still need more guard bits than are available.

### Guaranteed evaluation performance

Retired instructions, in millions, for one evaluation per cold process.
Verin uses its development build with the disk cache off; before and after use the same Python and build mode. Imports, parsing, input
construction and output rendering are outside the measured interval. mpmath
1.3.0 uses `mp.dps = digits` and is a speed reference, not an enclosure check.
Here 53 means **decimal digits**, not 53 bits. The baseline is `84701e94`.
The after column uses one final build for all families. `refused after`
reports measurements to a precision error; `≥` reports measurements to
an interruption, not the cost to finish. The constants are real values;
there is no separate complex input to benchmark for them.

| Constant | Digits | Verin before | Verin after | mpmath |
|---|---:|---:|---:|---:|
| `pi` | 53 | 1.14 | 1.14 | 0.12 |
| `E` | 53 | 1.48 | 1.52 | 0.20 |
| `log(2)` | 53 | 1.29 | 1.30 | 0.56 |
| `pi` | 1,000 | 44.56 | 15.00 | 1.96 |
| `E` | 1,000 | 135.82 | 13.18 | 1.64 |
| `log(2)` | 1,000 | 49.95 | 15.79 | 5.70 |
| `pi` | 10,000 | 3,516.45 | 583.27 | 63.39 |
| `E` | 10,000 | refused after 290,091.66 | 486.79 | 30.66 |
| `log(2)` | 10,000 | 4,011.45 | 627.93 | 156.79 |
| `pi` | 30,000 | 30,869.98 | 4,295.45 | 355.78 |
| `E` | 30,000 | refused after 456,987.58 | 3,555.16 | 153.13 |
| `log(2)` | 30,000 | 35,307.82 | 4,700.87 | 913.31 |

Above the small-input threshold, the constants use binary splitting of
exact rational series and one final directed division, with explicit tail
bounds. Independent linear sums bound the fast results using different
identities for π and log 2. `E` no longer depends on the old exponential
kernel's fixed-size relative-error accumulator. The evidence levels and
extracted kernel bodies do not change.

| Exponential | Digits | Verin before | Verin after | mpmath |
|---|---:|---:|---:|---:|
| `exp(5/4)` | 53 | 1.52 | 1.53 | 0.08 |
| `exp(5/4 + 3I/8)` | 53 | 2.85 | 2.92 | 0.30 |
| `exp(5/4)` | 1,000 | 134.34 | 14.56 | 3.78 |
| `exp(5/4 + 3I/8)` | 1,000 | 408.76 | 29.36 | 7.72 |
| `exp(5/4)` | 10,000 | refused after 288,725.13 | 485.43 | 307.05 |
| `exp(5/4 + 3I/8)` | 10,000 | refused after 288,747.33 | 1,000.67 | 620.53 |
| `exp(5/4)` | 30,000 | refused after 455,352.95 | 3,536.76 | 2,669.43 |
| `exp(5/4 + 3I/8)` | 30,000 | refused after 455,358.56 | 7,268.24 | 5,366.49 |

High-precision `exp` uses exact halving and binary splitting on short
dyadic inputs. The general path reduces by log 2, then uses adaptive
fixed-point multiplication in the Taylor recurrence and squarings. The
relative-error count is itself an integer, not limited to one limb. A
complex box combines the resulting magnitude with guaranteed circular
enclosures; independent ball-arithmetic series check real endpoints and a
complex point.

| Square root | Digits | Verin before | Verin after | mpmath |
|---|---:|---:|---:|---:|
| `sqrt(5/4)` | 53 | 6.52 | 1.10 | 0.05 |
| `sqrt(5/4 + 3I/8)` | 53 | 3.96 | 1.80 | 0.16 |
| `sqrt(5/4)` | 1,000 | 585.90 | 11.87 | 0.48 |
| `sqrt(5/4 + 3I/8)` | 1,000 | 1,041.55 | 23.32 | 1.75 |
| `sqrt(5/4)` | 10,000 | refused after 4,706,876.94 | 451.50 | 11.88 |
| `sqrt(5/4 + 3I/8)` | 10,000 | ≥493,547.52 | 922.29 | 61.49 |
| `sqrt(5/4)` | 30,000 | ≥517,553.81 | 3,371.14 | 53.37 |
| `sqrt(5/4 + 3I/8)` | 30,000 | ≥541,819.55 | 6,891.89 | 318.02 |

A `≥` before-count is a lower bound: the baseline process was interrupted
at 25 seconds without a result. The longer 10,000-digit real baseline
completed with a refusal. Exact half powers now use a principal square-root
enclosure rather than `exp(log(z)/2)`. At high precision the integer root
uses progressively larger prefixes and one directed Newton correction at
each size. Exact squared-endpoint inequalities check both real and complex
components independently.

| Logarithm and general power | Digits | Verin before | Verin after | mpmath |
|---|---:|---:|---:|---:|
| `log(5/4)` | 53 | 1.33 | 1.29 | 0.76 |
| `log(5/4)` | 1,000 | 313.10 | 24.55 | 18.33 |
| `log(5/4)` | 10,000 | 247,584.31 | 1,646.56 | 736.59 |
| `log(5/4)` | 30,000 | ≥248,241.46 | 11,838.22 | 4,616.06 |
| `log(5/4 + 3I/8)` | 53 | 3.06 | 2.84 | 1.54 |
| `log(5/4 + 3I/8)` | 1,000 | 568.99 | 70.92 | 25.10 |
| `log(5/4 + 3I/8)` | 10,000 | ≥260,461.46 | 5,263.96 | 1,302.44 |
| `log(5/4 + 3I/8)` | 30,000 | ≥252,090.02 | 42,608.12 | 9,484.39 |
| `(5/4)^(3/8)` | 53 | 2.76 | 2.65 | 0.83 |
| `(5/4)^(3/8)` | 1,000 | 669.32 | 61.93 | 22.23 |
| `(5/4)^(3/8)` | 10,000 | ≥206,386.98 | 5,768.52 | 1,140.03 |
| `(5/4)^(3/8)` | 30,000 | ≥128,286.53 | 49,005.44 | 8,111.11 |
| `(5/4 + 3I/8)^(3/8 + 5I/8)` | 53 | 4.08 | 4.12 | 1.90 |
| `(5/4 + 3I/8)^(3/8 + 5I/8)` | 1,000 | 1,060.80 | 111.07 | 33.33 |
| `(5/4 + 3I/8)^(3/8 + 5I/8)` | 10,000 | ≥249,689.59 | 9,946.76 | 2,130.66 |
| `(5/4 + 3I/8)^(3/8 + 5I/8)` | 30,000 | ≥254,464.98 | 84,529.16 | 16,591.74 |

For these rows, `≥` means the baseline was interrupted after 12 seconds
without a result. Real logarithms use a rectangularly split atanh series
near one and at medium precision. At high precision away from one they
use the arithmetic-geometric mean with an explicit bound on the elliptic
integral's remainder ([DLMF 19.8.5](https://dlmf.nist.gov/19.8.E5),
[19.12.1](https://dlmf.nist.gov/19.12.E1)). Complex logarithms also use a
principal point-angle enclosure, with rectangular splitting for arctangent.
General powers reuse these bounds and the exponential, keeping the
principal branch. Independent ball series check the logarithm and angles;
exact algebraic inequalities check a positive fractional power, and
independent logarithm, angle and exponential series check a complex power.

| Circular | Digits | Verin before | Verin after | mpmath |
|---|---:|---:|---:|---:|
| `sin(5/4)` | 53 | 5.38 | 1.40 | 0.32 |
| `sin(5/4)` | 1,000 | 51.09 | 13.49 | 5.85 |
| `sin(5/4)` | 10,000 | 4,668.59 | 478.53 | 373.06 |
| `sin(5/4)` | 30,000 | 41,285.06 | 3,518.03 | 3,028.65 |
| `sin(5/4 + 3I/8)` | 53 | 2.92 | 2.62 | 0.42 |
| `sin(5/4 + 3I/8)` | 1,000 | 252.78 | 26.14 | 9.81 |
| `sin(5/4 + 3I/8)` | 10,000 | ≥237,550.96 | 946.11 | 686.60 |
| `sin(5/4 + 3I/8)` | 30,000 | ≥229,416.73 | 6,973.40 | 5,712.69 |
| `cos(5/4)` | 53 | 1.45 | 1.42 | 0.32 |
| `cos(5/4)` | 1,000 | 51.10 | 13.58 | 5.85 |
| `cos(5/4)` | 10,000 | 4,669.63 | 479.01 | 373.26 |
| `cos(5/4)` | 30,000 | 41,277.98 | 3,524.00 | 3,028.81 |
| `cos(5/4 + 3I/8)` | 53 | 2.61 | 2.63 | 0.43 |
| `cos(5/4 + 3I/8)` | 1,000 | 252.61 | 25.87 | 9.81 |
| `cos(5/4 + 3I/8)` | 10,000 | ≥237,146.96 | 950.65 | 686.49 |
| `cos(5/4 + 3I/8)` | 30,000 | ≥230,918.09 | 6,962.31 | 5,712.98 |
| `tan(5/4)` | 53 | 1.47 | 1.46 | 0.33 |
| `tan(5/4)` | 1,000 | 51.44 | 13.77 | 6.02 |
| `tan(5/4)` | 10,000 | 4,686.17 | 496.65 | 381.90 |
| `tan(5/4)` | 30,000 | 41,431.67 | 3,663.52 | 3,075.79 |
| `tan(5/4 + 3I/8)` | 53 | 2.88 | 2.86 | 0.51 |
| `tan(5/4 + 3I/8)` | 1,000 | 253.95 | 27.52 | 10.42 |
| `tan(5/4 + 3I/8)` | 10,000 | ≥238,028.24 | 1,021.03 | 804.33 |
| `tan(5/4 + 3I/8)` | 30,000 | ≥229,845.97 | 7,442.08 | 6,693.04 |

A `≥` before-count is a 12-second lower bound. The circular functions
use exact halving and binary splitting for short dyadics; larger or
longer arguments still use verified range reduction and adaptive
fixed-point products. Complex arguments now use the same high-precision
real kernels for their circular and hyperbolic components. Independent
series check complex sine and cosine, and a separate double-angle formula
checks complex tangent.

| Direct hyperbolic | Digits | Verin before | Verin after | mpmath |
|---|---:|---:|---:|---:|
| `sinh(5/4)` | 53 | 5.69 | 1.66 | 0.11 |
| `sinh(5/4)` | 1,000 | 135.21 | 14.96 | 3.87 |
| `sinh(5/4)` | 10,000 | ≥187,314.31 | 502.12 | 309.41 |
| `sinh(5/4)` | 30,000 | ≥206,021.50 | 3,684.59 | 2,670.16 |
| `sinh(5/4 + 3I/8)` | 53 | 3.71 | 3.40 | 0.32 |
| `sinh(5/4 + 3I/8)` | 1,000 | 413.65 | 29.81 | 7.81 |
| `sinh(5/4 + 3I/8)` | 10,000 | ≥185,716.51 | 1,031.46 | 622.13 |
| `sinh(5/4 + 3I/8)` | 30,000 | ≥206,975.38 | 7,483.54 | 5,367.17 |
| `cosh(5/4)` | 53 | 1.68 | 1.65 | 0.11 |
| `cosh(5/4)` | 1,000 | 135.15 | 14.84 | 3.86 |
| `cosh(5/4)` | 10,000 | ≥199,763.90 | 504.90 | 309.14 |
| `cosh(5/4)` | 30,000 | ≥208,101.01 | 3,691.45 | 2,681.31 |
| `cosh(5/4 + 3I/8)` | 53 | 3.40 | 3.40 | 0.33 |
| `cosh(5/4 + 3I/8)` | 1,000 | 413.77 | 30.07 | 7.80 |
| `cosh(5/4 + 3I/8)` | 10,000 | ≥196,266.78 | 1,029.34 | 622.17 |
| `cosh(5/4 + 3I/8)` | 30,000 | ≥207,508.91 | 7,473.63 | 5,367.00 |
| `tanh(5/4)` | 53 | 1.72 | 1.72 | 0.11 |
| `tanh(5/4)` | 1,000 | 136.92 | 14.88 | 4.00 |
| `tanh(5/4)` | 10,000 | ≥190,756.29 | 509.19 | 318.82 |
| `tanh(5/4)` | 30,000 | ≥203,890.87 | 3,718.43 | 2,718.05 |
| `tanh(5/4 + 3I/8)` | 53 | 3.50 | 3.53 | 0.89 |
| `tanh(5/4 + 3I/8)` | 1,000 | 443.46 | 30.41 | 13.96 |
| `tanh(5/4 + 3I/8)` | 10,000 | ≥191,716.97 | 1,056.22 | 895.42 |
| `tanh(5/4 + 3I/8)` | 30,000 | ≥207,202.51 | 7,751.09 | 7,244.10 |

A `≥` before-count is a 12-second lower bound. The direct hyperbolic
functions share the high-precision exponential and circular enclosures.
They retain the near-zero and saturation bounds for real arguments, and
the denominator check for complex `tanh`. Independent rotated circular
series give inclusion checks for all three complex outputs.

| Inverse circular | Digits | Verin before | Verin after | mpmath |
|---|---:|---:|---:|---:|
| `arcsin(3/8)` | 53 | 5.60 | 1.70 | 0.83 |
| `arcsin(3/8)` | 1,000 | 231.04 | 43.75 | 10.83 |
| `arcsin(3/8)` | 10,000 | 152,156.79 | 3,672.10 | 683.85 |
| `arcsin(3/8)` | 30,000 | ≥237,643.22 | 31,112.41 | 5,533.02 |
| `arcsin(3/8 + 5I/8)` | 53 | 4.58 | 4.22 | 1.84 |
| `arcsin(3/8 + 5I/8)` | 1,000 | 533.87 | 74.09 | 29.98 |
| `arcsin(3/8 + 5I/8)` | 10,000 | ≥253,672.86 | 5,521.36 | 1,491.27 |
| `arcsin(3/8 + 5I/8)` | 30,000 | ≥163,359.27 | 44,321.55 | 10,517.18 |
| `arccos(3/8)` | 53 | 1.98 | 1.98 | 0.84 |
| `arccos(3/8)` | 1,000 | 261.01 | 47.99 | 10.92 |
| `arccos(3/8)` | 10,000 | 155,315.20 | 3,828.58 | 681.84 |
| `arccos(3/8)` | 30,000 | ≥208,811.50 | 32,243.12 | 5,461.33 |
| `arccos(3/8 + 5I/8)` | 53 | 4.52 | 4.44 | 1.86 |
| `arccos(3/8 + 5I/8)` | 1,000 | 512.99 | 64.65 | 30.17 |
| `arccos(3/8 + 5I/8)` | 10,000 | ≥241,895.92 | 4,853.91 | 1,503.34 |
| `arccos(3/8 + 5I/8)` | 30,000 | ≥226,221.31 | 37,904.01 | 10,521.56 |
| `arctan(5/4)` | 53 | 1.86 | 1.82 | 0.74 |
| `arctan(5/4)` | 1,000 | 256.54 | 28.49 | 10.49 |
| `arctan(5/4)` | 10,000 | 162,377.78 | 2,129.43 | 670.01 |
| `arctan(5/4)` | 30,000 | ≥188,677.62 | 17,609.75 | 5,379.26 |
| `arctan(5/4 + 3I/8)` | 53 | 4.33 | 4.35 | 2.32 |
| `arctan(5/4 + 3I/8)` | 1,000 | 678.43 | 84.39 | 43.74 |
| `arctan(5/4 + 3I/8)` | 10,000 | ≥235,649.44 | 6,604.37 | 2,438.75 |
| `arctan(5/4 + 3I/8)` | 30,000 | ≥246,236.24 | 53,999.52 | 17,860.30 |
| `arctan(x=-5/4, y=3/8)` | 53 | 2.01 | 1.90 | 0.82 |
| `arctan(x=-5/4, y=3/8)` | 1,000 | 287.59 | 46.58 | 10.40 |
| `arctan(x=-5/4, y=3/8)` | 10,000 | 183,323.37 | 3,784.88 | 670.45 |
| `arctan(x=-5/4, y=3/8)` | 30,000 | ≥228,325.88 | 31,872.37 | 5,404.21 |

A `≥` before-count is a 12-second lower bound. The inverse circular
functions reuse the retained principal-branch formulas with the fast
root, logarithm and angle primitives. Exact real and complex preimages
are recovered from independent forward-series enclosures; independent
arctangent and π bounds check the two-coordinate form. That form takes
real coordinates (complex coordinates are outside its domain).

| Inverse hyperbolic | Digits | Verin before | Verin after | mpmath |
|---|---:|---:|---:|---:|
| `arsinh(5/4)` | 53 | 2.03 | 1.97 | 0.83 |
| `arsinh(5/4)` | 1,000 | 448.10 | 34.55 | 19.28 |
| `arsinh(5/4)` | 10,000 | ≥204,161.22 | 1,707.67 | 800.09 |
| `arsinh(5/4)` | 30,000 | ≥231,061.38 | 12,219.39 | 5,057.90 |
| `arsinh(5/4 + 3I/8)` | 53 | 4.50 | 4.49 | 1.81 |
| `arsinh(5/4 + 3I/8)` | 1,000 | 676.61 | 67.80 | 29.43 |
| `arsinh(5/4 + 3I/8)` | 10,000 | ≥233,908.19 | 4,307.55 | 1,465.86 |
| `arsinh(5/4 + 3I/8)` | 30,000 | ≥240,836.31 | 33,889.88 | 10,388.76 |
| `arcosh(5/4)` | 53 | 1.41 | 1.38 | 0.65 |
| `arcosh(5/4)` | 1,000 | 52.64 | 16.21 | 6.80 |
| `arcosh(5/4)` | 10,000 | 4,287.08 | 645.77 | 189.17 |
| `arcosh(5/4)` | 30,000 | 37,946.90 | 4,814.82 | 1,128.00 |
| `arcosh(5/4 + 3I/8)` | 53 | 4.21 | 4.23 | 1.88 |
| `arcosh(5/4 + 3I/8)` | 1,000 | 578.90 | 62.73 | 30.08 |
| `arcosh(5/4 + 3I/8)` | 10,000 | ≥242,665.77 | 4,296.96 | 1,494.58 |
| `arcosh(5/4 + 3I/8)` | 30,000 | ≥240,292.54 | 33,801.23 | 10,542.27 |
| `artanh(3/8)` | 53 | 1.65 | 1.65 | 0.80 |
| `artanh(3/8)` | 1,000 | 276.56 | 26.79 | 18.83 |
| `artanh(3/8)` | 10,000 | ≥150,997.84 | 1,683.20 | 791.84 |
| `artanh(3/8)` | 30,000 | ≥240,861.42 | 12,044.66 | 4,993.72 |
| `artanh(3/8 + 5I/8)` | 53 | 3.68 | 3.72 | 2.26 |
| `artanh(3/8 + 5I/8)` | 1,000 | 740.67 | 80.51 | 42.98 |
| `artanh(3/8 + 5I/8)` | 10,000 | ≥198,190.76 | 5,302.95 | 2,378.47 |
| `artanh(3/8 + 5I/8)` | 30,000 | ≥240,187.33 | 42,829.56 | 17,646.83 |

A `≥` before-count is a 12-second lower bound. The inverse hyperbolic
functions also reuse the retained branch and interval formulas with the fast
primitives. Independent forward series for each real and complex case check
that these enclosures contain exact principal preimages. Both inverse
families were also checked against the one-sided limits on their cuts.

### Fixed cost at ordinary precision

Each cell is **baseline / same profile / current dev / mpmath**, in
millions of retired instructions. The baseline is `1eecd104`. “Same
profile” runs the current code using the baseline's optimization settings;
“current dev” uses moderate optimization for the numeric, elementary,
checking and shared API crates, and size optimization for the Python
binding. Release settings are unchanged. The four variants were
interleaved, with the median of three fresh processes per variant. Parsing,
operand construction, imports, and printing are outside the counter interval;
result creation and validation are inside it. The disk cache is off. The
first column uses `numeric()` at the default **53 binary bits** (mpmath
`mp.prec = 53`); the next two set matching decimal digit requests explicitly.
The 53-decimal-digit column corresponds to the small rows in the preceding
high-precision tables. mpmath 1.3.0 computes point values, not enclosures.

Operands match the earlier tables. The common real input is `5/4`, and its
complex counterpart is `5/4 + 3I/8`. For inverse sine, inverse cosine and
inverse hyperbolic tangent the inputs are `3/8` and `3/8 + 5I/8` instead.
Power uses `3/8` and `3/8 + 5I/8` as the respective exponents. The
four-product sum is built before calling `numeric`, and has 20 distinct
source nodes when the two uses of `5/4` share their input:

```text
exp(5/4)*sin(3/8) + log(9/8)*cos(7/8)
  + arctan(15/8)*sinh(1/8) + sqrt(3/2)*tanh(5/4)
```

| Workload | 53 bits (default) | 53 decimal digits | 1,000 decimal digits |
|---|---:|---:|---:|
| `pi` | 0.560 / 0.207 / 0.129 / 0.086 | 1.140 / 0.263 / 0.173 / 0.132 | 14.968 / 0.314 / 0.222 / 1.973 |
| `E` | 0.679 / 0.211 / 0.139 / 0.142 | 1.486 / 0.279 / 0.180 / 0.203 | 13.257 / 0.331 / 0.226 / 1.647 |
| `log(2)` | 0.641 / 0.280 / 0.177 / 0.427 | 1.286 / 0.347 / 0.213 / 0.567 | 15.776 / 0.398 / 0.259 / 5.701 |
| `arctan(x=-5/4, y=3/8)` | 0.901 / 0.392 / 0.257 / 0.568 | 1.860 / 0.848 / 0.597 / 0.820 | 46.943 / 7.856 / 7.576 / 10.368 |
| Four-product sum | 3.055 / 0.708 / 0.435 / 1.639 | 5.797 / 2.440 / 1.597 / 2.160 | 77.730 / 23.204 / 21.374 / 44.944 |
| `exp` (real) | 0.718 / 0.282 / 0.176 / 0.065 | 1.496 / 0.490 / 0.327 / 0.086 | 14.590 / 2.061 / 1.673 / 3.786 |
| `exp` (complex) | 1.275 / 0.435 / 0.239 / 0.276 | 2.912 / 0.847 / 0.559 / 0.309 | 29.345 / 4.366 / 3.655 / 7.732 |
| `sqrt` (real) | 0.690 / 0.377 / 0.228 / 0.048 | 1.095 / 0.422 / 0.264 / 0.061 | 11.784 / 0.578 / 0.417 / 0.485 |
| `sqrt` (complex) | 0.989 / 0.430 / 0.252 / 0.144 | 1.835 / 0.576 / 0.395 / 0.167 | 23.297 / 1.061 / 0.862 / 1.751 |
| `log` (real) | 0.620 / 0.283 / 0.179 / 0.547 | 1.294 / 0.533 / 0.356 / 0.750 | 24.608 / 7.087 / 6.763 / 18.339 |
| `log` (complex) | 1.260 / 0.652 / 0.426 / 1.081 | 2.847 / 1.094 / 0.698 / 1.534 | 71.020 / 14.495 / 14.018 / 25.109 |
| `power` (real) | 1.408 / 0.599 / 0.392 / 0.604 | 2.632 / 1.053 / 0.689 / 0.829 | 61.658 / 16.670 / 16.137 / 22.219 |
| `power` (complex) | 1.854 / 0.919 / 0.618 / 1.387 | 4.148 / 1.593 / 1.055 / 1.894 | 111.033 / 26.074 / 25.325 / 33.353 |
| `sin` (real) | 0.682 / 0.289 / 0.190 / 0.279 | 1.413 / 0.563 / 0.374 / 0.314 | 13.456 / 2.722 / 2.310 / 5.853 |
| `sin` (complex) | 1.203 / 0.434 / 0.259 / 0.362 | 2.625 / 0.947 / 0.661 / 0.422 | 26.146 / 4.790 / 4.163 / 9.807 |
| `cos` (real) | 0.677 / 0.296 / 0.190 / 0.284 | 1.400 / 0.568 / 0.383 / 0.315 | 13.503 / 2.717 / 2.316 / 5.848 |
| `cos` (complex) | 1.200 / 0.447 / 0.265 / 0.370 | 2.636 / 0.942 / 0.650 / 0.425 | 25.978 / 4.807 / 4.137 / 9.803 |
| `tan` (real) | 0.729 / 0.278 / 0.174 / 0.291 | 1.451 / 0.601 / 0.387 / 0.327 | 13.780 / 2.843 / 2.439 / 6.016 |
| `tan` (complex) | 1.478 / 0.438 / 0.247 / 0.399 | 2.881 / 1.093 / 0.782 / 0.510 | 27.422 / 5.538 / 4.861 / 10.416 |
| `sinh` (real) | 0.841 / 0.282 / 0.180 / 0.079 | 1.655 / 0.519 / 0.358 / 0.104 | 14.913 / 2.230 / 1.885 / 3.853 |
| `sinh` (complex) | 1.571 / 0.422 / 0.234 / 0.297 | 3.389 / 1.021 / 0.675 / 0.319 | 30.009 / 4.708 / 3.984 / 7.806 |
| `cosh` (real) | 0.832 / 0.273 / 0.165 / 0.079 | 1.638 / 0.506 / 0.354 / 0.105 | 14.816 / 2.221 / 1.839 / 3.853 |
| `cosh` (complex) | 1.573 / 0.427 / 0.254 / 0.301 | 3.405 / 1.024 / 0.689 / 0.324 | 30.030 / 4.733 / 3.992 / 7.800 |
| `tanh` (real) | 0.875 / 0.286 / 0.169 / 0.072 | 1.731 / 0.556 / 0.392 / 0.097 | 14.867 / 2.300 / 1.937 / 3.992 |
| `tanh` (complex) | 1.661 / 0.445 / 0.249 / 0.720 | 3.507 / 1.098 / 0.747 / 0.884 | 30.362 / 4.861 / 4.200 / 13.946 |
| `asin` (real) | 0.839 / 0.281 / 0.179 / 0.584 | 1.662 / 0.886 / 0.603 / 0.847 | 43.754 / 7.985 / 7.725 / 10.830 |
| `asin` (complex) | 2.295 / 1.179 / 0.934 / 1.316 | 4.267 / 1.773 / 1.327 / 1.845 | 74.109 / 15.297 / 14.728 / 30.012 |
| `acos` (real) | 0.967 / 0.283 / 0.174 / 0.577 | 1.980 / 0.891 / 0.629 / 0.834 | 47.813 / 8.028 / 7.737 / 10.905 |
| `acos` (complex) | 2.407 / 1.118 / 0.881 / 1.325 | 4.424 / 1.591 / 1.218 / 1.866 | 64.457 / 14.112 / 13.628 / 30.197 |
| `atan` (real) | 0.886 / 0.279 / 0.172 / 0.514 | 1.815 / 0.681 / 0.466 / 0.742 | 28.585 / 6.356 / 6.142 / 10.428 |
| `atan` (complex) | 1.856 / 0.810 / 0.565 / 1.624 | 4.365 / 1.362 / 0.910 / 2.317 | 84.177 / 19.204 / 18.403 / 43.738 |
| `asinh` (real) | 0.912 / 0.418 / 0.310 / 0.585 | 1.974 / 0.718 / 0.507 / 0.824 | 34.501 / 9.621 / 9.266 / 19.264 |
| `asinh` (complex) | 2.362 / 1.179 / 0.939 / 1.278 | 4.444 / 1.827 / 1.393 / 1.805 | 68.318 / 17.719 / 17.040 / 29.443 |
| `acosh` (real) | 0.705 / 0.318 / 0.221 / 0.484 | 1.363 / 0.408 / 0.281 / 0.648 | 16.315 / 0.395 / 0.285 / 6.832 |
| `acosh` (complex) | 2.245 / 1.124 / 0.881 / 1.347 | 4.195 / 1.711 / 1.298 / 1.877 | 62.907 / 15.226 / 14.634 / 30.116 |
| `atanh` (real) | 0.778 / 0.353 / 0.266 / 0.571 | 1.634 / 0.537 / 0.360 / 0.792 | 26.814 / 5.982 / 5.692 / 18.828 |
| `atanh` (complex) | 1.652 / 0.792 / 0.549 / 1.602 | 3.718 / 1.333 / 0.908 / 2.266 | 80.026 / 17.167 / 16.455 / 43.005 |

At default precision, 21 of 37 same-profile rows and 30 of 37 current-dev
rows meet the mpmath count. The median per-row current-dev count is about
63% of the same-profile count. The across-the-board target is not met:
π, real exp, both square roots, and real sinh, cosh and tanh remain
above mpmath. At 1,000 decimal digits, 36 of 37 same-profile rows and all
37 current-dev rows meet the mpmath count. The real square root takes
0.417M instructions in current dev versus 0.485M in mpmath. The four-product
sum takes 0.435M instructions at default precision versus 1.639M for
mpmath. These are end-to-end costs, not just elementary kernels.

The 53-bit Float rows use the same two decimal inputs rounded before
counting: `1.2345678901234567` and `-0.7654321098765432`. Counts below are
in **thousands**. “Repeated” is the median of 25 calls after 16 warm-up
calls in one process, taking the median over three processes, with the
disk cache still disabled. This separates first-use allocation and interning
from the steady-state arithmetic cost.

| Float operation | Cold: baseline / same profile / current dev / mpmath | Repeated: same four variants |
|---|---:|---:|
| Add | 240.0 / 71.0 / 72.6 / 30.5 | 67.2 / 39.4 / 29.8 / 22.2 |
| Multiply | 245.4 / 70.6 / 72.3 / 31.5 | 72.8 / 39.1 / 29.7 / 23.6 |
| Divide | 251.6 / 71.7 / 73.2 / 34.7 | 71.0 / 39.5 / 29.9 / 28.1 |

Mixing the same first Float with the exact dyadic `5/4` now uses the
rounded arithmetic path without constructing an intermediate expression.
No operand is rounded before the arithmetic. The Python operators also
read matrix shape and pending status together before choosing the dispatch
path. In nine alternating processes, before and after this change:

| Float and exact `5/4` | Cold (thousands) | Repeated (thousands) |
|---|---:|---:|
| Add | 152.4 / 65.7 | 49.8 / 28.3 |
| Multiply | 150.8 / 65.7 | 48.0 / 28.2 |
| Divide | 162.8 / 71.0 | 53.6 / 28.4 |

In that same run, repeated two-Float operations saved about 0.8K
instructions each. Cold two-Float counts were mixed.

**Where the time goes.** Instruction snapshots around the evaluation phases
and stack samples show different costs. After removing the second enclosure
pass, the default-precision closed evaluator still spent about 329K/445K/389K
instructions on π/exp/sqrt, respectively, including the first constant-cache
fill, definedness and box arithmetic. In the same instrumented build,
accuracy checking took about 18–19K and endpoint materialization about 16K
for those rows. These phase readings include the counter probes and are not
subtotals of the uninstrumented rows. At 1,000 digits the decimal rounding
proof alone took about 0.3M even with integer grid comparisons; it does not
render decimal text. The sampled stacks also show temporary allocation,
limb copies and small-limb series loops. Guard evaluation is part of the
closed evaluator, not an independently timed kernel in these rows. A
proved guard is now reused across retries, but an unresolved comparison
must be proved at better precision or the call fails closed.

The checker keeps intermediate enclosures inline rather than putting
another heap allocation around each box. It also moves mantissas out of
owned hook results rather than copying their limbs. At ordinary working
precision, short real series round the output midpoint to an inline
mantissa and widen the radius for the discarded bits. Short `sinh` and
`cosh` only build the requested output box. A 61-working-bit `exp(5/4)`
evaluation now fits within three allocations, down from five after the
checker changes. Seven alternating repeated samples against the prior
implementation saved about 7K instructions for real exp and 9K each for
real sinh and cosh.

Exact short dyadic points now travel to opted-in unary enclosure hooks on
the stack, rather than being materialized and serialized as input boxes.
The hooks still apply the same domain checks and return the same kind of
box; uncertain inputs and functions without the point hook use the ordinary
path. The 61-working-bit `exp(5/4)` checker call now allocates once instead
of twice. In seven alternating repeated samples, the affected scalar calls
save about 1–2K instructions and the four-product sum drops from 0.228M to
0.214M. Cold scalar gains are mixed.

At ordinary working precision, π and E hand the checker their certified
fixed-grid prefixes as single integers, without allocating a list for a
complex box. The checker normalizes the word before forming its real ball.
Both checker calls fit a zero-allocation budget at 61 working bits; larger
requests still use the normal per-precision cache. In seven alternating
samples, π and E saved about 14K instructions on the cold path and about
2K and 1.5K on repeated calls, respectively.

The rounding proof checks the first box at increased working precision and
only refines when it cannot prove the requested accuracy. Construction uses
that result once and still revalidates independently reconstructed values.
For an ordinary fractional decimal grid, a short window of the scaled
midpoint suffices when the full box is away from a rounding boundary.
For wide products the window is bounded directly from the few limb
products that intersect it; omitted low bits contribute a bounded carry.
The exact endpoint check still handles borderline cases. Prepared bit lengths size the working enclosure for modest decimal requests
without building a power of five. Once the grid is known, the prepared
limb blocks give the exact factor with at most one word multiplication
per limb.
Fixed-point seeds computed at build time provide certified bounds for π,
log 2 and E. At the ordinary working precision, π and E use one-word
prefixes whose distance from the next grid point is checked at build time.
Beyond the seed, bounded caches still reuse and extend bounds.
The fractional decimal grid is built directly from powers of five and
binary shifts. Short dyadics use bounded stack intermediates, and larger
or unsupported operands take the general path. Short complex elementary
series also multiply their real factors on the stack, rounding each
product outward, and use a common sum-of-squares denominator for
complex `tan` and `tanh`. When the short denominator excludes zero,
these quotients also bound both endpoints with directed stack arithmetic. Short real inverse angles use bounded
fixed-point series directly, with principal-quadrant reconstruction for
`atan2`. Short positive real logarithms and narrow exponential
arguments use a shared fixed-point grid; the exponential widens its
result for the input radius before passing it back to the evaluator. Short
complex square roots on a bounded grid use directed machine-word roots
and a directed quotient, choosing the larger component to avoid
cancellation. Short real dyadic square roots carry the integer remainder
between precision lifts, without constructing the full zero-padded
radicand. The first lift can keep both the correction and the remainder
on the stack. Wider limb-aligned lifts append a nonoverlapping correction
in place in the new root, instead of creating a shifted root first.
The final lift does not
need the remainder: the floored Newton estimate is within one grid unit
of the root. Ordinary scalar arithmetic also skips the sum and integral
recognizers. The evidence level, extracted kernel bodies, and
working-precision cap are unchanged.

In a later run with warm caches and instrumented phases, Python entry
through argument conversion and engine entry cost about 45K instructions,
compared with 20K/44K/49K for default-precision π/exp/sqrt evaluation itself.
Accuracy checking and result construction added about 37–44K across these
cases. At 1,000 digits, the real square root spent about 247K on evaluating
the box and 87K on the decimal-grid check. Each phase includes a probe
worth about 6K instructions, so these figures locate costs rather than
replacing the paired measurements.

The Python binding keeps short argument lists on the stack, and shared
observing dispatch borrows flat arguments that are already free of pending
values. Pending or nested inputs still go through normal observation.
A separate repeated-call comparison against the immediately preceding
implementation saved about 3–4K instructions on each of π, E, real exp,
and real sqrt. The cold measurements include first touches of different
code paths and do not show a uniform gain.

In nine alternating fresh-process samples against the preceding version,
the wider root lifts reduced the 1,000-digit real square root from 0.567M
to 0.548M instructions. With warm pages and repeated calls, the same
comparison was 0.261M to 0.253M. These are a separate comparison from
the full matrix's three-sample medians.

A dispatch-only diagnostic with the original optimization settings returned
an already constructed `Approximation` from the numeric operation. After 16 warm-up calls, the median of 35
calls in each of three processes was about 53K instructions. The same
probe measured about 113K for `sqrt(5/4)` and 104K for `exp(5/4)` with
warm caches and real enclosure evaluation. This is the cost of the
current dispatch path in that diagnostic, not a theoretical lower bound.
It already exceeds the 48K mpmath square-root count in the paired table,
so further improvements to the root arithmetic alone cannot close that gap.
The dispatch-only change was not retained and is not part of the paired counts.

**Page-ready diagnostic.** A second paired run touched one byte every
4 KiB in the loaded extension's text and data segments before opening the
counter interval. It did not call `numeric`, fill the constant caches, or
construct a result before counting. The baseline, current dev build and
mpmath used the same setup, with a median of three fresh processes per workload.
This isolates first touches of the native library from evaluation and
result construction; it does not replace the cold table above.

| Workload | Precision | Baseline / current dev / mpmath (millions) |
|---|---:|---:|
| `pi` | 53 bits | 0.279 / 0.065 / 0.098 |
| `E` | 53 bits | 0.427 / 0.077 / 0.143 |
| `exp` (real) | 53 bits | 0.435 / 0.070 / 0.068 |
| `sqrt` (real) | 53 bits | 0.367 / 0.075 / 0.062 |
| Four-product sum | 53 bits | 2.731 / 0.241 / 1.688 |
| `sqrt` (real) | 1,000 digits | 11.439 / 0.233 / 0.501 |

With the extension pages ready, 35 of 37 current-dev default rows and all
37 of the 1,000-digit rows meet the mpmath counts. Real exp and sqrt
still spend more than mpmath at default precision. The cold
target remains unmet.

### Raising the working limit

The public/work-precision cap stays at **100,000 bits**. A temporary build
with a 220,000-bit numeric and elementary-hook ceiling completed the cases
below at 60,000 decimal digits (about 199,316 bits), including decimal
rounding of both endpoints. No scratch, exponent or proof limit was lifted.
These are cold, one-call samples; peak memory is the whole process, including
the interpreter, not an allocation bound.

| Example | 30,000 digits (B instructions) | 60,000 digits (B instructions) | 30,000 → 60,000 digits (peak MiB) |
|---|---:|---:|---:|
| `pi` | 4.30 | 16.13 | 36.0 → 38.0 |
| `sin(1)` | 3.49 | 13.20 | 35.4 → 36.5 |
| `sqrt(5/4 + 3I/8)` | 6.89 | 26.25 | 35.9 → 36.8 |
| `exp(5/4 + 3I/8)` | 7.27 | 27.29 | 35.8 → 37.0 |
| `log(5/4)` | 11.85 | 43.95 | 37.3 → 40.1 |
| `arctan(x=-5/4, y=3/8)` | 31.92 | 130.55 | 37.7 → 42.3 |
| `arcsin(3/8 + 5I/8)` | 44.32 | 176.56 | 39.2 → 44.4 |
| `(5/4 + 3I/8)^(3/8 + 5I/8)` | 84.50 | 347.83 | 41.5 → 47.2 |

Doubling the precision used 3.7–4.1× the retired instructions here; the
largest case used 347.83 billion instructions. Observed peak memory grew
by at most about 5.8 MiB, but that does not bound harder inputs: the
rectangular series keeps O(√p) powers of up to p bits at scale p, and exact
binary-split products can be much longer than p. Guards, argument reduction,
near-cut cancellation, and failed rounding can cost extra precision or a
retry. The constant cache can compute at twice its previous scale, and exact
endpoint conversion independently limits `|exponent| + mantissa_bits` to
2²⁰; several working scales also stop at 2²⁰. Those are not interchangeable
with a public precision limit.

A **bounded opt-in** near 200,000 requested bits looks feasible with separate
working headroom (the tested prototype used 220,000 bits). A blanket
increase is not yet justified. Before shipping one, align the public and
hook limits, keep the existing scratch/exponent/endpoint refusals and evidence
rules, budget time and memory for refinement and cache growth, and verify
near-cut, large-exponent, long-mantissa and cancellation cases at the new
ceiling. An input whose precision cannot be established must still fail
closed. The prototype is not part of the shipped change.

### Literal readings and complex enclosures (approved 2026-12-18)

- `exact(value)` reads decimal text exactly, including signed exponents:
  `exact("1e-5")` is 1/100000 and `exact("2.5E3")` is 2500. A Python float
  is read from its shortest `repr`: `exact(0.1)` is 1/10 and
  `exact(0.1 + 0.2)` is 30000000000000004/100000000000000000. `exact` does
  not take `read_as`; bare decimals are still not expression syntax.
- `Float(value, digits=…, read_as="printed")` uses that decimal reading.
  `read_as="stored"` uses the exact binary value. For a string the stored
  reading first converts the decimal to the nearest binary64 (ties to even),
  as Python's `float` does. A NumPy floating scalar supplies its own shortest
  decimal and exact binary ratio without widening or narrowing it first.
  Verin rounds the selected value once at the requested precision and in
  the active rounding mode. `float(verin_float)` explicitly converts the
  stored value back to a Python float; Verin zero has no sign.
- Text and host floats require `read_as`. The error for omitting it shows
  both rounded values at the requested precision; a misspelling suggests the
  closest choice. The readings can differ even below 53 bits: `"936.440650"`
  at 50 bits can double-round. At 53 bits rounding `0.1` toward zero also
  distinguishes them. A Verin value has one meaning: `Float(value, bits=…)`
  rounds it once, and `read_as` does not apply. Host floats in arithmetic
  remain refused; use an explicit `Float` or `exact("0.1")`.
- `ComplexInterval(real=Interval(…), imaginary=Interval(…))` is the
  rectangle given by its two intervals. Its `.real` and `.imaginary`
  components are the corresponding intervals. `z.numeric(digits=…)` on a
  closed non-real value returns an `Approximation` with a `ComplexInterval`
  as `.enclosure`; both components must meet the requested precision.

### Numeric stack as built

- `Float(value, bits=…)` (or `digits=…`) stores a binary dyadic and its
  precision. Explicit `digits` selects the ceiling of the number of binary
  bits needed for that many decimal digits. Arithmetic on rounded operands
  uses the active precision and rounding. Exact operands are not first
  rounded to that precision. A closed elementary call refines its guaranteed
  enclosure until both endpoints round to the same value, or declines.
- `value.numeric(bits=…)` (or `digits=…`) returns an `Approximation` of a
  closed value. In each component, exact values have coincident endpoints;
  otherwise the engine requires both endpoints to round to the same
  requested number of significant digits or bits in nearest-even mode,
  irrespective of the caller's rounding setting. If an approximate
  imaginary component could be zero, evaluation refines rather than
  guessing whether the result is real. Unresolved values (including free
  symbols and undefined functions) fail with `PrecisionNotReached`, not a
  sample.
- The operations share the Rust/Python/C declaration table. Rust `float`
  and C `verin_float` accept an expression or decimal text via `Value` or
  `verin_value`, respectively; the host-float form carries `[printed text,
  numerator, denominator]` with a positive power-of-two denominator.
  Neither rounded nor guaranteed results are promoted to formal evidence.

### Display and reconstruction (approved 2026-12-18)

`str` and the default `to_text` show digits, not a constructor. In binary64
range, the engine rounds the exact value to the nearest binary64 value
(ties to even), then writes a shortest round-trip decimal for that double.
For example, `Float("0.1", bits=53, read_as="printed")` displays `0.1`, and
`pi.numeric(bits=100)` displays `3.141592653589793…`. The decimal prefix uses
C/Python-compatible exponents (`1.2345e-30`). A `Float` at 53 bits or below
has no ellipsis in range; higher-precision Floats and Approximations do.

For an `Approximation`, both ends of its guaranteed enclosure must agree
on that rounding; if necessary, the engine refines the enclosure for
presentation without changing the stored `.enclosure`. If it still cannot
decide, the one-line form uses the reconstruction spelling rather than
making up digits. A complex result applies the same rule to each component.
Beyond the finite binary64 range (including nonzero magnitudes below the
least subnormal), the display instead rounds to 17 significant decimal
digits and appends `…`. `describe()` identifies that case.

Everything `repr` prints parses back as Python code. It reconstructs the
exact value, including its precision and, for an `Approximation`, its
source and enclosure. Use `Float.bits` for the stored binary precision,
`.enclosure` for the guaranteed region, and `describe()` for the full
numeric information. The one-line display is not a reconstruction form:
even a subnormal binary64 value's shortest decimal need not round back
in Verin's wider exponent range. Write `exact("0.1")` for an exact decimal,
or use the appropriate `Float` reading explicitly.

## Infinities

`infinity`, `-infinity`, and `complex_infinity` are `InfiniteValue`s, not
`Number`s. `infinity - infinity` and `0 * infinity` raise `Undefined`.

### As built (2026-12-17; names marked proposed in open questions)

**Model.** `±∞` are the extended reals' `⊤` and `⊥` (Lean's `EReal`), as
[principles](principles.md) and [expressions and types](expressions-and-types.md)
say. `complex_infinity` is the one point at infinity of the Riemann sphere
(Lean: the `cobounded` filter of `ℂ`). A value at an infinity is the limit
there: `exp(-∞) = 0` because `exp x → 0` as `x → -∞` along the reals. Where
the limit does not exist the value raises `Undefined`; where it exists but is
not one of the three values (`ⅈ·∞`, `log(-∞)`), the expression stays as built.
No rule ever returns a finite value an infinity does not determine.

**Representation.** Three nullary built-ins with fixed identifiers,
registered by `core-functions` like `true` and `false`: `infinity`,
`negative_infinity` (printed `-∞`; one atom, `EReal`'s `⊥`, not the product
`-1·∞`), and `complex_infinity`. Why atoms and not `-1·∞`: the facts of `-∞`
(negative, an extended real) belong on one node; Python classifies a value by
its function alone (`InfiniteValue` costs no extra node read on products);
and every rule recognizes an infinity with one comparison. Why fixed
identifiers: the arithmetic rules recognize them on their cold path without a
registry lookup.

**Facts.** `±∞`: in `ExtendedReals` (not `Reals`, not `Complexes`), positive
or negative, nonzero, scalar. `complex_infinity`: in `ExtendedComplexes`,
nonzero, scalar, no sign. All three carry the kernel fact bit `HAS_INFINITY`,
which propagates to every ancestor like `HAS_PENDING`.

**Finite means proved finite.** `HAS_INFINITY` marks explicit infinities
only: a symbol in `ExtendedReals`, `ExtendedComplexes`, or an interval
closed at `∞`, a call of a function with an extended codomain, and a
quantity with extended values never carry it, yet may be infinite. So no
operation reads "no `HAS_INFINITY`" as "finite". The kernel's one test is
`Facts::is_finite_scalar`: a scalar with no shape, in `ℕ`, `ℤ`, `ℚ`, `ℝ`,
or `ℂ` (finite, as in Lean), with no infinity inside. Construction rules
(their `eligible`) use it, and `Ctx::may_be_infinite(e)` finds a part of
`e` that fails it (an infinity, or a scalar not proved finite), entering
only parts that are not proved finite scalars.

**Zero cost when absent.** The finite-scalar rules (sums, products, powers,
the elementary functions) already skip arguments that are not finite complex
scalars; `HAS_INFINITY` is one of the markers they test. The infinity rules
run only on that skip path, so construction without infinities does the same
work as before (measured: `just bench --compare`, see the hand-in).

**Arithmetic at construction** (`crates/core-functions/src/infinite`; Lean
`Verin.Rules.Infinities`, counterexamples `Verin.MustFail.Infinities`):

| Input | Result | Lean |
|---|---|---|
| `∞ + t`, `-∞ + t`, every other `t` a finite real | `∞`, `-∞` (lost definedness kept as a guard) | `infinityAddReal`, `negativeInfinityAddReal` |
| `∞ + ∞`, `-∞ + -∞` | `∞`, `-∞` | `infinityAddInfinity`, `negativeInfinityAddNegativeInfinity` |
| `complex_infinity + t`, every other `t` finite | `complex_infinity` | `complexInfinityAdd` |
| `∞ + -∞`; `complex_infinity` plus any infinity | `Undefined` | `MustFail.infinityMinusInfinity` |
| `∞ + x` with `x` not proved real (`x + ∞`, `ⅈ + ∞`) | kept, all or nothing (finite terms still collect) | — |
| `c·∞`, `c` a finite real of known sign, or a signed infinity | `∞` or `-∞` by the sign of the product | `infinityMultiplyPositive`, `infinityMultiplyNegative`, `negativeInfinityMultiplyPositive`, `negativeInfinityMultiplyNegative` |
| `c·complex_infinity`, `c` finite nonzero or infinite | `complex_infinity` | `complexInfinityMultiply`, `complexInfinityMultiplyInfinity` |
| `0·∞` (a zero number or a factor proved zero) | `Undefined` | `MustFail.zeroTimesInfinity` |
| `x·∞` with the sign of `x` unknown | kept; known signs absorbed (`-2·x·∞` is `x·(-∞)`) | — |
| `v^0` for an infinite `v` | `1` (the empty product, as `0^0`) | `infinityPowerZero`, `negativeInfinityPowerZero` |
| `∞^a`, `a` a positive real | `∞` | `infinityPower`, `infinityRealPowerPositive` |
| `(-∞)^n`, `n` a positive integer | `∞` (even `n`), `-∞` (odd) | `negativeInfinityEvenPower`, `negativeInfinityOddPower` |
| `complex_infinity^n`, `n` a positive integer | `complex_infinity` | `complexInfinityRealPowerPositive` |
| `v^a`, `v` infinite, `a` a negative real (so `1/∞ = 0`) | `0` | `infinityRealPowerNegative`, `negativeInfinityRealPowerNegative`, `complexInfinityRealPowerNegative` |
| `r^∞`, `r^-∞` for an exact rational `r > 0`, `r ≠ 1` | `∞` or `0` by `r` against 1 | `powerInfinityAboveOne`, `powerInfinityBelowOne`, `powerNegativeInfinityAboveOne`, `powerNegativeInfinityBelowOne` |
| `0^∞` | `0` | `zeroPowerInfinity` |
| `∞^∞`, `∞^-∞` | `∞`, `0` | `infinityPowerInfinity`, `infinityPowerNegativeInfinity` |
| `1^∞`, `1^-∞`, `0^-∞` | `Undefined` | `MustFail.oneToInfinity` |
| anything else (`(-∞)^(1/2)`, `x^∞`, `(-2)^∞`) | kept | — |

*Why all or nothing in sums:* absorbing a real term while keeping `x + ∞`
would make the canonical form depend on the order terms arrive, and the
settled-sum fast path (construction and conditions) must agree with the full
rule. Kept sums stay kept when a finite term is added.

**Elementary functions** (Lean `Verin.Rules.InfiniteFunctions`, limits along
the reals): `exp(∞) = ∞`, `exp(-∞) = 0`, `log(∞) = ∞`, `arctan(±∞) = ±π/2`,
`tanh(±∞) = ±1`, `sinh(±∞) = ±∞`, `cosh(±∞) = ∞`, `|v| = ∞` for every
infinite `v`, `sqrt(∞) = ∞` (a power). `sin`, `cos`, and `tan` at `±∞` or
`complex_infinity`, and `exp(complex_infinity)`, raise `Undefined`
(`MustFail.sineAtInfinity`). Other calls (`log(-∞)`, `arcsin(∞)`,
`real_part(∞)`) stay as built and have no facts.

**Comparisons and sets.** `ExtendedReals` holds `±∞`, `Reals` does not.
`Interval(0, infinity, left_open=True, right_open=True)` has real, positive
members; closed at an infinity, its members are extended reals.

**Elsewhere.** Every operation that uses the laws of a field on parts
treats a part that may be infinite like an infinity: with `x` in
`ExtendedReals`, `x - x` is undefined at `x = ±∞`, not `0`.

- Polynomial algebra (`factor`, `cancel`, `together`, `gcd`, `resultant`,
  Gröbner bases, `degree`) refuses a part that is not a finite scalar
  (`NotPolynomial`: ring laws fail, `∞ - ∞`). `expand` leaves such a value
  as built (`(x + 1)·∞` is `∞` for `-1 < x < 0`, `x·∞ + ∞` is undefined
  there; `(x + 1)² - x²` stays as it is for `x` in `ExtendedReals`).
- `simplify` leaves a part that may be infinite as it is.
- `solve` returns equations with a part that may be infinite unsolved
  (`is_complete` false): `x + 1 = x` holds at `x = ±∞`.
- Linear algebra reads such an entry as no polynomial generator: the
  determinant of `[[x, 1], [x, 1]]` is `x - x` as built, and `inverse`
  refuses (`NotPolynomial`).
- `derivative` refuses (`InvalidArgument`) a value with an infinity or a
  part that may be infinite.
- The derivative of a function with an `ExtendedReals` codomain has an
  `ExtendedReals` codomain, not `Reals`.

Substitution is construction, so `(x**2 + 1).substitute({x: infinity})` is `∞` and
`(x - x**2).substitute({x: infinity})` raises `Undefined`; limits are the
separate operation.

**Printing.** One-line `∞`, `-∞` (a negative term in sums: `x - ∞`),
`complex_infinity`; LaTeX `\infty`, `-\infty`, `\tilde{\infty}`; code form
`infinity`, `-infinity`, `complex_infinity`. Everything printed parses back.

**Python and C.** `verin.infinity` and `verin.complex_infinity`; the class
`InfiniteValue` (a sibling of `Number`). In C, `verin_construct` with the
names `infinity`, `negative_infinity`, `complex_infinity`.

## Large exact values

Ordinary construction stops folding exact values at 10,000 bits:
`factorial(10**6)` stays symbolic. A ratio of compact factorials with
nearby nonnegative integer arguments cancels their common prefix, in either
orientation; `factorial(1000001)/factorial(1000000)` is `1000001` without
computing either factorial. The short product uses the same construction cutoff.

`.evaluate()` computes the full value on request for exact factorials and
closed integer/rational arithmetic (`+`, `*`, and integer powers). It obeys
active work limits and leaves arithmetic with symbolic arguments symbolic.
