# Primitive rows in exact lexicographic order conversion

Shape-position FGLM expresses higher powers and other variables in a
Krylov basis. In wider quotients, Bareiss elimination spent most of its
work handling the large integer minors of those scaled columns. Reducing
each augmented row to its primitive integer representative preserves the
linear system while reducing the sizes of subsequent products. Smaller
quotients still use Bareiss, and a singular Krylov matrix still falls
back to general FGLM.

Three alternating before/after rounds, with two warm samples per engine
per round, compared Katsura lexicographic bases against Mathematica 15.
The cache was off, and Verin instruction counts subtract the empty
harness. The table gives medians of the round medians. The complete
reduced bases matched Mathematica in every round.

| Size | Before instructions | After instructions | Mathematica instructions | Before ms | After ms | Mathematica ms | After/Mathematica instructions |
|-----:|--------------------:|-------------------:|-------------------------:|----------:|---------:|---------------:|-------------------------------:|
| 4 | 17.990M | 17.937M | 134.320M | 1.38 | 1.31 | 9.47 | 0.134× |
| 5 | 576.017M | 381.398M | 1,253.153M | 43.41 | 28.08 | 84.38 | 0.304× |
| 6 | 65,174.876M | 14,420.646M | 14,602.217M | 4,570.67 | 1,095.53 | 933.40 | 0.988× |

At size six, instruction cost fell by 77.9% and reached instruction
parity, though wall time remains 17% higher than Mathematica. The
baseline executable used `9ea07407`; the candidate changed only the
order conversion in this timed path.
