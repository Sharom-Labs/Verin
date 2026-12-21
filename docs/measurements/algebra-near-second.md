# Exact univariate algebra near the one-second mark

These are paired release measurements following the shared
[near-second scaling methodology](2026-12-20-near-second-scaling.md): the
anchor is selected on Mathematica's side, not by choosing a favorable
Verin size. The acceptance band was 0.75–1.5 s in Mathematica 15.0.0. Both
engines had a 10 s cap per invocation. Verin's process allowance includes
parsing and output; the timing column covers the operation only. An
unanswered invocation must not be counted as a timing ratio or included
in a slope fit. The warm-up was disabled and completed checks below use
three paired samples. The GCD cap stopped the pairing after the first
Mathematica sample.

| Family | Size | Verin / Mathematica wall (s) | Verin / Mathematica retired instructions | Check |
| --- | ---: | ---: | ---: | --- |
| Partial fractions | 1,152 | 0.126 / 0.833 | 2.506 B / 13.307 B | Identical partial fractions |
| Dense factorization | 900 | 3.493 / 0.986 | 39.497 B / 12.908 B | Exact product value at the check point and matching factor-degree multiplicities |
| Dense GCD, original anchor (below band on rerun) | 24,300 | 1.036 / 0.180 | 11.043 B / 2.202 B | Exact value at the comparison point up to a unit |
| Dense GCD, recalibrated anchor | 115,200 | cap / 0.809 | — / 12.387 B | No Verin answer within the process limit |

The separate three-sample Mathematica calibration at 115,200 was 1.072 s.
Local log-log fits of the largest three *checked* rungs per family (same
shared fitting routine) describe these ranges only:

| Family | Fitted sizes | Wall slopes (V/M) | Instruction slopes (V/M) |
| --- | --- | ---: | ---: |
| Partial fractions | 648, 972, 1,152 | 2.49 / 1.98 | 2.58 / 1.98 |
| Dense factorization | 480, 720, 900 | 3.16 / 2.08 | 3.32 / 2.34 |
| Dense GCD | 10,800, 16,200, 24,300 | 1.06 / 1.14 | 1.17 / 1.11 |

The inputs are the registered `apart_univariate`, `factor_univariate` and
`gcd_univariate` sweeps. To retry the measured points with the shared driver:

```sh
just bench-mathematica sweeps --limit 10 --verin-timeout 10 --stop 10 \
    --point apart_univariate:1152 --point factor_univariate:900 \
    --point gcd_univariate:24300 --point gcd_univariate:115200 \
    --store target/algebra-near-second.json
```

Partial fractions on the split linear workload used to cap before this
rung. Computing residues directly from known distinct linear factors
avoids expanding and then refactoring a denominator that is already split.
This shortcut is not a claim about repeated poles or irreducible factors;
those still use the general decomposition. All four new paired rungs
(432, 648, 972, 1,152) passed the exact partial-fraction comparison.

For factorization, recombining from a short log-derivative lift removed
the earlier cap at size 480. The larger calibrated point still loses by
about 3.5× in wall time and 3.1× in instructions. The result has the right
factorization; the gap is not explained by comparing different degrees or
by output formatting.

For dense GCD, half-GCD and exact fast convolution handle large modular
images. The original anchor was also affected by untimed work: with a
large rational comparison point, expression substitution could exceed
the *whole process* allowance independently of the GCD. The dense
univariate check now uses an integer point. The checked rungs 7,200,
10,800, 16,200 and 24,300 all return within the allowance, but Verin is
behind at each of them. The 24,300 Mathematica result varies substantially
across runs, so the new value is not used as a one-second anchor.
