# Smaller exact splits for dyadic series

A profile of the 30,000-digit algebraic exponential put roughly two-thirds
of its sampled time in the exact split, followed by the chunk recombination.
The split no longer includes the last term's unused denominator factor or a
common power of two in every numerator. After the first chunk, the exponential
and cosine splits also leave out the exact identity term. Only their small
corrections enter the recombination products. The truncation and Taylor-tail
bounds are unchanged.

Paired retired instructions, in millions, from `c038cad0` (control) and
`a45d4f4a` (candidate); seven measured samples per A/B/B/A leg, one thread,
after warm-up. All 56 numeric workloads enclosed the independent refined
references at the requested precision on both builds.

| Numeric workload | Control | Candidate | Change |
|---|---:|---:|---:|
| `neighbor_exp_algebraic_30000` | 769.2 | 754.4 | −1.9% |
| `power_complex_30000` | 4,089.9 | 4,018.8 | −1.7% |
| `neighbor_exp_real_1000` | 1.211 | 0.969 | −20.0% |
| `neighbor_exp_complex_1000` | 2.637 | 2.151 | −18.4% |
| `neighbor_exp_real_30000` | 139.3 | 135.1 | −3.0% |
| `neighbor_exp_complex_30000` | 343.6 | 334.9 | −2.5% |
| `asin_complex_30000` | 3,205.0 | 3,099.9 | −3.3% |
| `neighbor_atan_algebraic_5000` | 99.3 | 91.9 | −7.5% |
| `neighbor_atan_algebraic_30000` | 2,033.1 | 1,959.8 | −3.6% |
| `neighbor_log_algebraic_5000` | 53.2 | 48.5 | −8.9% |
| `neighbor_log_algebraic_30000` | 971.3 | 943.4 | −2.9% |

The first two reductions were repeatable but below the conservative 2%
noise floor. The other listed changes exceeded both that floor and the
sample spread. No regression exceeded both thresholds. The 1,000-digit
algebraic exponential was unchanged.
