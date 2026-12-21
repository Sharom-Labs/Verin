# Exact composed series and real-path limits

## Where the work went

- At order 320, sampling `sin(sin(x))` put most of the time in large
  integer division and GCDs under rational arithmetic. The sine/cosine
  and sinh/cosh differential equations now share the exponential
  generating basis: when the input derivatives are integral, the
  recurrence uses only integers, with one conversion per result
  coefficient. This works in the fractional-power coordinate of a
  Puiseux series too. Handling a nonzero constant
  argument still uses the original addition formulas and branch rules.
- For sparse rational powers, normalize by the leading coefficient and
  rescale the local coordinate before running Miller's recurrence.
  The rescaling clears the denominators of the input and leaves enough
  powers of the exponent denominator for the binomial coefficients.
  Integer division must be exact at every step; an ineligible input
  still uses the rational or symbolic recurrence. Fractional powers
  request *relative* input precision directly, rather than relying on
  repeated padding to discover terms beyond a large valuation shift.
- The inverse trigonometric and hyperbolic functions still use the
  branch-checked derivative or integral. The inverse branches through
  zero can cancel their own forward function locally, without expanding
  either layer. This is not a general-purpose series reversion operation.
  In the other cases that use a reciprocal derivative,
  integrate the direct quotient instead of multiplying by a separate
  dense reciprocal. This applies in the `1/x` coordinate at infinity
  as well as at finite centers.
- High-order Taylor remainder limits spent time expanding the inverse
  monomial in the quotient. An exact monomial power now stays a monomial;
  it does not fill a long buffer of known zero coefficients. In exp-log
  limits a real exponential of a divergent real argument, and a real
  logarithm of a positively divergent argument, can use the inner
  limit before setting up another scale comparison.
- Along a real path we can prove that the product of a vanishing
  amplitude with bounded sine/cosine factors tends to zero. Sums,
  products and positive integer powers of these bounded factors are
  allowed. The squeeze is a fallback after the ordinary limit is
  undecided, so already-solvable products do not pay for the bound.
  Tangent is not bounded, and a real-path squeeze does not
  prove the corresponding two-sided complex limit. Recording a rule
  citation does not by itself certify the result.

## Edit-to-test and proposed split

The landing at `78b2554d` built 2,073 tests in 167.286 s, with 168.864 s
from edit to test result. This is the full landing build, not the
latency of a targeted calculus test. In the warm worktree after the
last code edit, the targeted Rust build took 9.41 s and its 202 tests
ran in 0.06 s. The C-program test build after touching the series
source took 42.89 s and rebuilt calculus, numeric, the public engine,
session, and C. These are Cargo elapsed times, excluding time queued
for a build slot; shared-machine scheduling still affects both.

`cargo tree --locked -i verin-calculus -e normal` shows two immediate consumers of
`verin-calculus`: the public engine and `verin-numeric`. The latter
imports only the bridge for pending sums, finite or geometric terms, and
inverse-power tails. Its dependency on the series and limits code is
incidental. It also has much broader downstream use through the public
engine, C and Python adapters, and the session crate.

**Proposal, not implemented:** extract the discrete folds and numerical
sum bridge as one small internal crate. Keep registration and operation
names unchanged at the facade; point `verin-numeric` directly at the new
crate. The bridge already shares the fold's scoped input and tail
recognizers, so exporting a new callback protocol or duplicating those
helpers would make this less cheap. The discrete fold references to
`no_limit` and `oscillation_bounds` are registry lookups, not a
reason for the new crate to depend back on calculus. Preserve the head
names and registry order. This removes the numeric rebuild edge; the
public engine and its test binaries still have to relink. Measure the
same warm test commands before and after the split to see whether it
pays for itself. Do not split derivatives away in the same patch:
series and limits use derivative dependency analysis and several shared
rules, so that would make the boundary wider without removing another
normal dependency edge.

## Release comparison

The control is `78b2554d`; the candidate includes the merge from local
`main` at `2ee7b0c9`. Each A/B/B/A leg takes the median of warmed calls
with one engine worker and the operation cache off. Instruction counts
subtract the harness floor. Fresh Mathematica 15.0.0 comparisons use
the same expressions, endpoints, and inclusive orders, and check exact
normal series coefficients or exact limit values. The stored tangent
measurement is from [`sweeps.json`](../../benchmarks/mathematica/sweeps.json).

| Request | Control | Candidate | Mathematica |
|---|---:|---:|---:|
| `sin(sin(x))`, order 80 | 9.27 ms | 0.684 ms | 154 ms |
| `sin(sin(x))`, order 160 | 89.7 ms | 3.38 ms | 1.70 s |
| `sin(sin(x))`, order 320 | 1.01 s | 16.1 ms | — |
| `cosh(sin(x))`, order 320 | 986 ms | 16.8 ms | — |
| `arcsin(x + x² + x³)`, order 160 | 3.92 ms | 1.90 ms | 3.45 ms |
| `arctan(tan(x))`, order 160 | 52.5 ms | 7.54 µs | 143 ms |
| `arcsin(1/x + 1/x² + 1/x³)` at infinity, order 160 | 3.51 ms | 1.91 ms | 165 ms |
| `(1 + x + x² + x³)^(1/3)`, order 160 | 2.47 ms | 1.08 ms | 2.36 ms |
| `sqrt(1 + x^(2/3) + x^(4/3) + x²)`, order 160 | 4.57 ms | 2.97 ms | 5.66 ms |
| `log(cos(1/x))` at infinity, order 160 | 2.28 ms | 2.27 ms | 98.6 ms |
| `tan(x)`, order 320 | 11.5 ms | 11.1 ms | 224 ms (stored) |

The zero limits of `sin(x)/x` at infinity, of
`exp(-x)·(sin(exp(x)) + cos(log(x))²)` at infinity, and of
`x·sin(1/x)` on both real sides of zero were previously unevaluated.
They now agree exactly with Mathematica, with warmed medians of
28–54 µs versus 1.8–14.7 ms. The real limit of
`exp(-exp(exp(exp(x)) + x))` at infinity remains zero and uses 0.73×
the control's instructions. The nested logarithm
`log(log(exp(exp(x)) + x))/x` remains 1 and uses 0.94× the instructions.
No nonexistence claim is made for the unbounded tangent factor.

The order-486 exponential-remainder limit took 26.5 ms versus 30.7 ms
on the control (1.02× instructions). The order-486 binomial-remainder
limit was slower as a whole: 36.7 ms versus 35.1 ms, with 1.20×
instructions. In isolation the order-486 `sqrt(1+x)` expansion used
0.52× the instructions, so the whole-limit cost is not in generating
the square-root jet alone. The 1,094-term radical limit took 6.81 ms
versus 6.17 ms (1.03× instructions). All three retained their exact
answers; the Taylor remainder values were also checked against the
first uncancelled coefficients.

All 44 release rechecks preserved the exact result and cutoff from the
validated runs, including independent square identities for the
right-sided Puiseux roots. The 59-case small-input control returned
identical results and used 0.946× instructions and 0.940× wall time
in geometric mean. The largest isolated changes were +1.7% in
instructions and +3.3% in wall time, on different cases.

## Short-input gate recheck

The original composition test had acquired two additional
inverse-branch checks. Those checks now have their own test, preserving
coverage at the origin and at `π`. Short inverse compositions skip the
extra branch probe, and short powers use the original integer-prefix
recurrence with rational fallback rather than scaling the whole lattice.

Against `74204acb`, twelve samples per binary were interleaved A/B/B/A
with the same warm-up. The minimum instruction count avoids counting
preemption and page faults; allocation and peak heap counts are medians.

| Matched test | Instructions (min) | Allocations | Peak heap |
|---|---:|---:|---:|
| Short compositions | 2,000,052 → 2,000,046 | 546 → 546 | 19,266 → 19,266 B |
| Fractional coefficients after integral ones | 2,889,906 → 2,527,670 | 394 → 394 | 41,094 → 35,462 B |
