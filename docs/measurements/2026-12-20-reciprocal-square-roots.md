# Reciprocal iteration for wide roots of short dyadics

The wide short-dyadic root profile showed costly division and large
products. A reciprocal-root iteration now starts from an integer stack
seed, grows its precision while bounding the Newton error, and turns the
result into a square-root enclosure with one short multiplication. Exact
short squares still return exact points; less expensive short-precision
calls continue to use the existing lift.

Paired retired instructions, in millions, from `c038cad0` (control) and
`9111e74a` (candidate), seven calls per A/B/B/A leg, one thread, after
warm-up. Both builds passed the independent enclosure and width checks
for all 16 square-root, exponential, and rational-power rows measured.

| Numeric workload | Control | Candidate | Change |
|---|---:|---:|---:|
| `neighbor_sqrt_real_30000` | 26.15 | 18.96 | −27.5% |
| `neighbor_sqrt_complex_30000` | 88.70 | 81.55 | −8.1% |
| `power_real_30000` | 93.94 | 86.89 | −7.5% |

The other rows stayed below the instruction noise floor (the larger of
2% of control or the sample spread on either build).

The original reciprocal grid was one bit coarser than the ordinary wide
root grid. It could trigger an extra evaluation downstream: the checked
30,000-digit algebraic sine spent 22% more instructions. Restoring the
ordinary grid (`42c79c95`) reduced that row from 25.65 to 18.51 million
instructions compared with `c038cad0`, while retaining the real and
complex square-root gains (−27.3% and −7.5% in the same paired run).
