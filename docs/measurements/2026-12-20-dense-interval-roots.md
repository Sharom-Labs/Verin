# Ending dense interval roots at the Newton estimate

An interval square root already widens the midpoint result by a derivative
bound. For that midpoint only, the dense root can use the final Newton
estimate and its one-cell enclosure without squaring the final correction
to decide exactness. Exact point calls still use the exact remainder.

Against `27db6aba` (the dense remainder change alone), `dc255ed9` used
5.8% fewer instructions for `neighbor_sqrt_complex_30000` and 12.0%
fewer for `power_real_30000`. Against `c038cad0`, the combined reductions
were 13.1% and 25.7%. Both comparisons used seven calls per A/B/B/A leg,
one thread, after warm-up, with independent enclosure and width checks.

For `neighbor_sqrt_complex_1000`, single-call counters were noisy enough
to obscure the gain. In six separate A/B/B/A rounds with 23 calls per
leg, the combined change reduced the median instruction count in every
round, by 9.7–10.8% compared with `c038cad0`. All results passed the same
independent checks.
