# Exact univariate algebra near the one-second mark

These are paired release measurements following the shared
[near-second scaling methodology](2026-12-20-near-second-scaling.md): the
anchor is selected on Mathematica's side, not by choosing a favorable
Verin size. The acceptance band was 0.75–1.5 s in Mathematica 15.0.0. Both
engines had a 10 s cap per invocation. Verin's process allowance includes
parsing and output; the timing column covers the operation only. An
unanswered invocation must not be counted as a timing ratio or included
in a slope fit. The warm-up was disabled and completed checks below use
three paired samples. Dense GCD was measured separately and is not part
of this follow-up.

| Family | Size | Verin / Mathematica wall (s) | Verin / Mathematica retired instructions | Check |
| --- | ---: | ---: | ---: | --- |
| Partial fractions | 1,152 | 0.126 / 0.833 | 2.506 B / 13.307 B | Identical partial fractions |
| Dense factorization | 900 | 3.493 / 0.986 | 39.497 B / 12.908 B | Exact product value at the check point and matching factor-degree multiplicities |

Local log-log fits of the largest three *checked* rungs per family (same
shared fitting routine) describe these ranges only:

| Family | Fitted sizes | Wall slopes (V/M) | Instruction slopes (V/M) |
| --- | --- | ---: | ---: |
| Partial fractions | 648, 972, 1,152 | 2.49 / 1.98 | 2.58 / 1.98 |
| Dense factorization | 480, 720, 900 | 3.16 / 2.08 | 3.32 / 2.34 |

The inputs are the registered `apart_univariate` and `factor_univariate`
sweeps. To retry the measured points with the shared driver:

```sh
just bench-mathematica sweeps --limit 10 --verin-timeout 10 --stop 10 \
    --point apart_univariate:1152 \
    --point factor_univariate:480 --point factor_univariate:900 \
    --store target/algebra-near-second.json
```

Partial fractions on the split linear workload used to cap before this
rung. Computing residues directly from known distinct linear factors
avoids expanding and then refactoring a denominator that is already split.
This shortcut is not a claim about repeated poles or irreducible factors;
those still use the general decomposition. All four new paired rungs
(432, 648, 972, 1,152) passed the exact partial-fraction comparison.

For factorization, recombining from a short log-derivative lift removed
the earlier cap at sweep size 480. That rung is still open for performance
work: the checked pair took 0.460 s in Verin and 0.253 s in Mathematica.
The larger calibrated point still loses by about 3.5× in wall time and
3.1× in instructions. The gap is not explained by comparing different
degrees or by output formatting.
