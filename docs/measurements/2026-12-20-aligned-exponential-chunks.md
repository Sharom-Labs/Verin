# Aligning exponential chunks with the final grid

The algebraic exponential profile was dominated by Taylor products and
reconstruction. Choosing chunk widths backwards from the final precision
leaves a full final lift instead of an independently sized short tail.
The later corrections also omit prefix bits that cannot contribute even
one unit at the working grid. Small reduced arguments use this splitting
at moderate precision, without switching other moderate inputs over.

Paired retired instructions, in millions, from `c038cad0` (control) and
`2522cf05` (candidate), seven calls per A/B/B/A leg, one thread, after
warm-up. Both builds passed the independent reference and width checks
on all 56 numeric workloads.

| Numeric workload | Control | Candidate | Change |
|---|---:|---:|---:|
| `neighbor_exp_algebraic_30000` | 771.43 | 725.04 | −6.0% |
| `neighbor_exp_algebraic_1000` | 4.38 | 3.57 | −18.4% |
| `neighbor_log_algebraic_30000` | 973.34 | 923.89 | −5.1% |

No regression exceeded both 2% of the control and the sample spread of
each build. Independent endpoint tests also cover uneven precisions and
both signs of full-width inputs.
