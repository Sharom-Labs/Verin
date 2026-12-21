# Exact series coefficients and wide limiting sums

The principal gap was a dense logarithm such as `log(cos(x))`. A release
sample at order 960 put the hot stack in the coefficient recurrence:
large integer division and GCDs under rational multiplication and
addition. For `exp(sin(x))`, which already has an integer recurrence,
the cost was instead the growing integer products and binomial weights.
The stored exponential and tangent ladders did not show a parity gap.

The remainder-limit sample spends its measured work in the series
expansion, not in deep Gruntz recursion. The Taylor subtraction in the
numerator is a wide sum of mostly monomials. Repeatedly building a new
prefix visits and copies coefficients that the next term cannot affect.
The radical sum at infinity also uses the leading-series method; its
terms overlap more, so improving the accumulation cannot eliminate the
work of expanding the radicals.

Three exact changes address these costs:

- If the coefficients of `w` are integral in the factorial basis, compute
  the derivatives of `log(1+w)` by solving `(1+w)L′ = w′` in that basis.
  The constant divisor is 1, so the recurrence is integral. Integrating
  shifts the derivative sequence by one slot; convert to ordinary
  coefficients only once, at the end. Short and sparse inputs, symbolic
  coefficients, logarithmic terms and nonintegral derivatives still use
  the old recurrence. The argument can be a Puiseux series: all these
  steps are in its common fractional-power coordinate.
- For a fractional power with unit leading coefficient and integral input
  coefficients, clear the small exponent denominator in the Miller
  recurrence. An exact integer division certifies each next coefficient;
  at the first noninteger, keep the computed prefix and continue over the
  rationals. This does not change the choice of branch or the cutoff.
- Accumulate wide sums into a single coefficient buffer on a common
  exponent grid. Stop at the earliest unknown coefficient, preserve the
  log bounds, and normalize once at the end. If exponent grids differ,
  use the existing common-denominator addition. Short sums keep their
  original path.

## Measurement and checks

The control is `2cfad1bb`. The release comparison uses one engine worker,
cache off and A/B/B/A with seven measured calls per leg after warm-up.
The median instruction count subtracts the measured harness floor.
Wall medians are reported, but the stored runs were not contemporaneous;
instruction counts are the more stable comparison. Stored Mathematica
15.0.0 timings are from [`sweeps.json`](../../benchmarks/mathematica/sweeps.json)
and the earlier [real-workload](2026-12-20-series-limits-polynomial-workloads.md)
and [sized-limit](2026-12-21-limits-bases-solving-scaling.md) runs. The
wider follow-ups use one control and three warmed candidate calls per
size. No Mathematica timings were rerun.

The named series include a shifted center, Laurent poles and removable
singularities. The ring-series benchmarks add fractional exponents.
The named results were compared as exact Laurent polynomials with the
[stored answers](../../benchmarks/mathematica/real-workload-answers.json).
All control and candidate outputs agree term for term, including the
reported orders. Each sized-limit value was checked against its closed
form. The wide logarithm also satisfies its differential identity and the
wide fractional power satisfies its defining algebraic identity, both
through the full requested order. The Rust tests check the dense-log
identity at Taylor and Puiseux orders, and require a limit to recover the
first noncancelled coefficient after a wide Taylor subtraction.

## Results

All 121 individual requests completed and passed the exact checks: 52
series expansions and 69 limits. Each of the 100 requests with a stored
Mathematica median is faster in elapsed time; the closest is the order-40
log quotient (0.548 ms versus 0.812 ms). Some intermediate sizes in the
historical limit ladders have timings without a recorded comparison of
answers; the new limit values independently match the closed forms, but
those older times are not themselves new correctness checks. No speed
comparison is claimed past the last available Mathematica result.

| Request | Control ms | New ms | Mathematica ms | Control → new instructions |
| --- | ---: | ---: | ---: | ---: |
| `log(cos(x))`, order 160 | 33.68 | 2.44 | 25.30 | 209.76 M → 18.60 M |
| `log(cos(x))`, order 640 | 6,208 | 124.4 | 3,178 | 25.09 B → 523.10 M |
| `log(cos(x))`, order 1024 | 29,444 | 342.5 | 8,299 | 138.45 B → 2.05 B |
| Eighth root of a rational function, order 320 | 12.78 | 2.22 | 15.42 | 55.86 M → 18.11 M |
| Eighth root of a rational function, order 2560 | 730.4 | 237.5 | 1,056 | 4.16 B → 1.69 B |
| `exp(sin(x))`, order 640 | 102.4 | 103.6 | 2,611 | 730.69 M → 728.75 M |
| `tan(x)`, order 640 | 70.39 | 70.35 | 1,941 | 515.50 M → 521.68 M |
| `log(1+x)/(1-x-x^2)`, order 960 | 32.52 | 30.42 | 643.9 | 202.11 M → 201.55 M |
| Radical-sum limit, 144 terms | 0.865 | 0.773 | 893.7 | 5.04 M → 4.79 M |
| Exponential-remainder limit, order 31 | 0.542 | 0.349 | 701.7 | 3.40 M → 2.12 M |
| Square-root-remainder limit, order 31 | 0.397 | 0.314 | 334.9 | 2.14 M → 1.75 M |
| Exponential-remainder limit, order 486 | 100.74 | 30.38 | — | 697.45 M → 150.87 M |
| Square-root-remainder limit, order 486 | 89.37 | 30.98 | — | 596.07 M → 156.11 M |

The full Gruntz suite passes its stated exact values and retires 39.60 M
instructions versus 13.41 B stored. The full ring-series suite also passes
its stated Puiseux values and retires 8.77 M instructions, but the aggregate
Mathematica record is marked unchecked. The nine separately checked
ring-series timings are included in the table's underlying comparison.

For 59 small requests, eight alternating release processes, each with 81
calls per request, gave geometric-mean new/control ratios of 0.992 in
instructions and 0.993 in elapsed time. The same protocol against two
copies of the control gave 1.000 and 0.999. This is no broad slowdown, not
an assertion that every individual timing is lower: the largest increase
was about 0.26 µs on a 6 µs call (`self-power-at-origin`; retired
instructions up 1.2%). An early factorial-basis prototype more than doubled
the work in the sparse order-640 log quotient. Requiring a genuinely dense
logarithm argument kept that workload on its shorter recurrence and removed
the regression.
