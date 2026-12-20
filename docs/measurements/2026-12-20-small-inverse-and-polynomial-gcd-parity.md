# Small exact inverses and factored polynomial GCD parity

The comparisons cover the `TimeInvGE` C and D inverses and the
`TimeGCD_LinearDenseQuadraticGCD` polynomial GCD cases at indices 3 and 6.
C is a Gaussian rational matrix, so a nonzero determinant there needs no
condition. D is symbolic and retains the condition that its **full**
determinant is nonzero, even where individual entries cancel factors.

Release Verin was compared with main (`04b29abe`) in four alternating
process pairs, with caching disabled and one thread. The medians use six
post-warm-up samples per process. Instruction counts are retired
instructions with the harness floor subtracted. Input construction and
output formatting are outside the timed region. Mathematica uses the
recorded 15.0.0 workload medians with its cache cleared before each call.
Elapsed times are supplementary; the parity criterion is instructions.

| Workload | Main ms | Verin ms | Mathematica ms | Verin / Mathematica instructions | Verin / main instructions |
|---|---:|---:|---:|---:|---:|
| `TimeInvGE.time_C[0]` | 0.033 | 0.022 | 0.031 | 0.902× | 0.597× |
| `TimeInvGE.time_D[0]` | 0.260 | 0.121 | 0.212 | 0.643× | 0.467× |
| `LinearDenseQuadraticGCD.time_op[3]` | 0.054 | 0.010 | 0.060 | 0.189× | 0.158× |
| `LinearDenseQuadraticGCD.time_op[6]` | 0.120 | 0.012 | 0.077 | 0.193× | 0.098× |

## What changed

- For small sparse matrices, the inverse shares minors between cofactors
  and uses those cofactors directly, rather than multiplying and exactly
  dividing expanded products in Gauss–Jordan. Row denominators are
  restored column by column. Numeric complex entries share the conjugate
  and norm of the determinant, and fixed-width fractions are reduced
  before conversion to arbitrary-precision integers.
- When affine diagonal entries divide the primitive determinant in the
  output polynomial ring and the remaining part is a unit or is proven
  irreducible, the inverse cancels these certified factors separately.
  If the test is inconclusive, the ordinary polynomial GCD still reduces
  each entry. Neither path weakens the determinant condition.
- For two already factored polynomials with a shared factor, the
  remaining factors can be proven coprime without expanding the full
  inputs: powers of nonassociate affine polynomials are coprime, and two
  polynomials whose difference is a nonzero constant are also coprime.
  The GCD keeps the shared factor, combines the exact rational contents,
  and expands only the answer. Other inputs use the ordinary GCD.

## Verification

All four outputs matched main and the outputs checked independently in
Mathematica. The check used exact differences for both GCDs (up to sign)
and every inverse entry. It also checked both matrix products against the
identity and compared D's condition with the original matrix determinant.

All 109 matrix and polynomial GCD regression workloads matched main.
Of these, 49 used fewer instructions and 60 were within
measurement noise. None was slower.

Formatting and scoped Clippy passed, along with 285 regular Rust checks,
50 slow Rust checks, and 242 Python checks. The existing slow determinant
allocation flag is unchanged from main (444,208 bytes).
