# Retired instructions for exact matrix powers

The stored matrix-power workloads include powers of dense matrices with
Gaussian rational or polynomial entries. On the baseline, `TimePow16.time_D[0]`
was the most expensive correctly answered SymPy workload by retired instructions.
Within the measured matrix power, the profile showed two recurring costs:
coefficient accumulation in the modular matrix products and reconstruction
of the Gaussian integer coefficients.

The product loop now accumulates `b · (p − d)` for the negative contribution
`−b · d`, including when `d` is zero. The difference is a multiple of the
prime `p`, removed by the one reduction per accumulated coefficient. Each
sum of two products fits within 63 bits, so it can be widened after the sum.
The reconstruction uses Horner evaluation of earlier mixed-radix digits
modulo each prime, with one reduction per earlier digit instead of separately
reducing both the partial value and the radix product. Its digit buffer fits
on the stack. Neither change affects the prime list, reconstruction bounds,
or exact expanded output.

## Measurement

`just bench --compare d9a215b4 --baselines never --only sympy- --rounds 3 --repeats 3`
alternates release builds with the same harness and checks against the stored
answers. Only the operation's retired instructions are counted; setup,
startup and result checking are outside the region. The two file-backed
Jacobians use the pinned suite data. No reference system was rerun.

An A/A comparison using the same revision for both builds gave a median
absolute log ratio of 0.0047. Each A/B result is judged against the largest
of the per-workload A/A drift, the A/A and A/B sample spread, and the
harness's minima (2% and 300 instructions). The comparison covers 450 real
workloads. The baseline already disagrees with six nested-angle printer
snapshots and cannot run the lighthouse Jacobian's variable list; the
speed comparison uses the other 443.

| Workload | Before | After | Change | A/A drift |
| --- | ---: | ---: | ---: | ---: |
| `TimePow16.time_B[0]` | 15,539,159 | 14,010,818 | −9.84% | +0.16% |
| `TimePow16.time_D[0]` | 5,666,463,541 | 5,297,683,520 | −6.51% | −0.01% |

The full comparison flagged ten possible slowdowns. A nine-process,
nine-run paired recheck of their families and the sixteenth powers found
no slowdown above the floor on any of its 48 workloads. The two gains in
the table reproduced: 15,811,822 → 14,493,199 (−8.34%) and
5,665,770,952 → 5,298,091,213 (−6.49%), respectively. The initial
result for `TimePow16.time_A[0]` did not reproduce above the floor.
All 443 correct baseline answers remained correct in the full comparison.
