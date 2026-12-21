# Bounded quotients in wide exponential sums

At 30,000 digits, the algebraic exponential profile spent most of its
samples in the chunked Taylor sums and their integer products and divisions.
The exponential already budgets error on its working grid, so it does not
need an exact floor for each Taylor sum. For a sufficiently wide divisor,
use the existing bounded Newton quotient without an exact verification
product. If the divisor is much shorter than the quotient, keep ordinary
division. Recombine the chunks with the existing exact wide multiplier and
allow up to four working units for each sum and its Taylor tail.

Paired retired instructions from release builds with the default Rust
backend, one worker, cache off, seven calls after warm-up per A/B/B/A leg.
Printing and verification were untimed. For each row, every result met the
requested width and contained the stored independently refined reference;
all four intervals also shared an intersection in each component.

| Workload | Digits | Before (million) | After (million) | Change |
|---|---:|---:|---:|---:|
| Algebraic exponential | 30,000 | 701.67 | 664.16 | −5.3% |
| Algebraic logarithm | 30,000 | 803.33 | 763.40 | −5.0% |
| Complex exponential | 30,000 | 335.73 | 335.78 | <0.1% |

The two algebraic reductions exceed both 2% and the spread of the
paired instruction samples. The other controls—the complex exponential
and the algebraic exponential at 50, 250 and 1,000 digits—did not change
beyond that tolerance. The 30,000-digit algebraic exponential still uses
2.81 times the instructions of the stored Wolfram Engine 15.0.0 result.
