# Exact polynomial expansion

When many term products land in a compact range of packed keys, accumulate
coefficients by key instead of sorting products and merging sorted runs. A
bound on the number and magnitude of contributions to each slot makes signed
128-bit accumulation exact. Sparse key ranges, coefficients that do not fit,
and insufficient memory retain the existing paths. When the result is an
integer polynomial in finite scalar symbols, reuse the canonical factor and
term order already found by the builder. An already-expanded sum of canonical
monomials can return before the operation sets up a polynomial reader or looks
for a scoped ring; recording retains the certificate path.

## Paired measurements

Baseline: `19277fcf`. Both Verin executables were built in release mode. The
sweep times the product expansion, not input expansion or result printing;
the workload rows time the public operation with the same setup as the benchmark
harness. The disk cache is off and Verin runs on one thread. Instruction counts
exclude the measurement floor. Small sweeps use three alternating pairs of five
warm samples; Fateman 20–25 and Sparse 8–12 use one cold pair each. Workloads
use seven alternating pairs of nine samples. Mathematica 15.0.0 medians are
stored results; the kernel was not rerun. Ratios are Verin retired instructions
divided by Mathematica retired instructions; wall times are separate.

| Sweep or workload | Baseline Verin ms | Changed Verin ms | Mathematica ms | Instruction ratio, baseline → changed |
|---|---:|---:|---:|---:|
| Fateman 5 | 0.986 | 0.664 | 1.242 | 0.441× → 0.297× |
| Fateman 10 | 21.29 | 18.03 | 42.23 | 0.371× → 0.322× |
| Fateman 15 | 403.25 | 113.51 | 464.04 | 0.495× → 0.124× |
| Fateman 20 | 5,350.37 | 774.68 | 4,064.22 | 0.850× → 0.138× |
| Fateman 25 | 66,458.88 | 5,032.12 | 18,226.75 | 1.669× → 0.144× |
| Sparse 2 | 0.271 | 0.160 | 0.328 | 1.112× → 0.612× |
| Sparse 4 | 9.234 | 4.492 | 5.289 | 1.474× → 0.683× |
| Sparse 6 | 153.45 | 61.71 | 49.78 | 1.380× → 0.635× |
| Sparse 8 | 1,090.91 | 466.60 | 307.72 | 1.244× → 0.612× |
| Sparse 10 | 4,386.44 | 3,198.94 | 1,360.35 | 1.128× → 0.595× |
| Sparse 12 | 13,355.65 | 8,000.15 | 6,898.91 | 0.991× → 0.577× |
| `TimeExpand.time_expand_nothing_todo[0]` | 0.000959 | 0.001000 | 0.010 | 0.441× → 0.400× |
| `TimeExpand.time_expand_arit[0]` | 0.01433 | 0.01375 | 0.023 | 0.963× → 0.927× |

The already-expanded workload was 3.32× in the older stored comparison, but
this branch's paired baseline already uses a monomial scan. Moving that scan
forward saved a further 9% of retired instructions; elapsed time at this scale
varied by more than the difference shown. The larger sparse cases achieve
instruction parity, not wall-time parity with Mathematica.

The complete expanded outputs agreed in every A/B sweep, independently of
fingerprints. Each included size also has a passing stored Mathematica
fingerprint check; Sparse 14 is omitted because the stored run has no verified
Verin result to compare. Both expansion workloads returned identical answers
in every pair and passed the stored Mathematica checks. All 110 additional
polynomial and factor workloads matched exactly between the Verin builds; the
largest control median instruction increase was 1.7% (174 instructions),
with overlapping sample ranges. No control had a regression above 2%.
