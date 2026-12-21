# Wide circular rotations and arctangent lifts

Complex power and complex arcsine at 30,000 decimal digits were the
largest remaining default-backend instruction gaps in the numeric
workload ranking. Both profiles reached wide circular bit bursts:
complex power through its final exponential and arcsine through its
arctangent refinement.

The burst now uses the existing exact wide-product routine for its
rotations. That routine still falls back for small or lopsided operands
and uses the optional native backend when it is available. In the
arctangent correction, only a bounded value of the small tangent is
needed. Using the Newton quotient estimate avoids the product used to
verify its exact floor; the enclosure budget now allows two grid units
for the quotient instead of one.

## Paired measurements

Default Rust backend, release builds, seven measured calls per A/B/B/A
leg, after warm-up. The operation timings exclude printing and answer
verification. Each exact printed interval met the requested width and
contained the stored refined reference. The four intervals from the
paired run also had a common intersection in each component. Retired
instructions are the primary metric; wall times were not isolated.

| 30,000-digit workload | Before (million) | After (million) | Change |
| --- | ---: | ---: | ---: |
| Complex arcsine | 2,753.64 | 2,574.20 | −6.5% |
| Complex logarithm | 918.62 | 917.03 | −0.2% |
| Complex power | 3,269.49 | 3,115.79 | −4.7% |
| Algebraic sine | 18.56 | 18.55 | <0.1% |
| Algebraic arctangent | 396.81 | 398.47 | +0.4% |

The arcsine and power reductions exceed both 2% and the spread of the
paired instruction samples. Both workloads still trail the stored
Wolfram Engine 15.0.0 results on the default Rust backend; this change
does not close those gaps. The other three rows were unchanged at 2%
tolerance. More aggressive changes to Taylor splitting
were below the 2% threshold when tried separately and are not included.
