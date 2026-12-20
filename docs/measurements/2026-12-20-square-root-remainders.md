# Carrying square-root remainders through Newton lifts

The 30,000-digit complex square-root profile spent much of its time in
large integer products and quotient/remainder. The two square roots in
that path have different radicands: one sparse and one dense. The dense
root now carries each prefix's exact remainder up to the next lift,
just as the sparse path does, so the prefix square is not recomputed.
The final floor and exactness still come from the exact residual.

Paired retired instructions, in millions, from `c038cad0` (control) and
`643f561f` (candidate); seven measured calls per A/B/B/A leg, one thread,
after warm-up. Both builds passed the independent reference-enclosure
and width checks for all 56 numeric workloads.

| Numeric workload | Control | Candidate | Change |
|---|---:|---:|---:|
| `neighbor_sqrt_complex_30000` | 88.27 | 81.44 | −7.7% |
| `power_real_30000` | 93.96 | 79.38 | −15.5% |
| `neighbor_gamma_half_30000` | 38.56 | 31.39 | −18.6% |
| `neighbor_sqrt_complex_1000` | 0.461 | 0.429 | −6.9% |

The first three changes exceeded the 2% floor and the sample spread of
both builds. The 1,000-digit complex root had a lower median in two
runs, but the sample spread was larger than the change. The wide real
square root of a short dyadic was unchanged; it already reuses its
remainders. No regression exceeded both thresholds.
