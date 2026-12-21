# Dense univariate factorization at scale

The [near-second sweep](2026-12-20-near-second-scaling.md) timed a product
of three dense integer polynomials of degrees `n`, `n`, and `floor(n/2)`.
Size 480 is thus a degree-1200 input. Mathematica 15.0.0 took 1.112 s at
that size and the original Verin run hit the 10 s process cap. The retest
uses the same deterministic inputs and retains those stored Mathematica
observations rather than selecting a new anchor.

## What the profile found

The current-main control completed size 480 in 5.10 s of operation time
(58.94 billion instructions). The original cap therefore did not reproduce
in that sample. During the three-second profile, all 1,255 samples in
factorization were inside a recursive full-precision Hensel lift. The
large lift was being built before recombination could start, despite an
existing short lift for the log-derivative filter.

Use the short lift also for reconstruction: the additive filter identifies
candidate subsets and an exact division certifies a split. A failed short
reconstruction is not an irreducibility result. If the filter cannot
certify that no split exists or reconstruct a divisor, recombination can
still take the existing full-precision route. Split children are factored
recursively with their corresponding modular leaves.

In a short-lift build before row fusion, the profile at 480 attributed
about 40% of factorization samples to dense Berlekamp elimination.
Fuse two adjacent pivot rows when both pivots are already available. The
second multiplier depends only on the first update at its pivot, so the
lower coefficients receive both updates in one pass with one modular
reduction each. This uses the same triangular elimination and records
both multipliers for exact recovery of the preimage.

## Checked results

Values are medians of three fresh Verin calls, except for the profiled
current-main control at 480 (one call). Mathematica observations are
unchanged from the stored sweep. Instruction counts subtract the counter
floor. At 480 the new Verin process median was 0.284 s including output.

| Sweep size | Verin control wall (s) | Verin new wall (s) | Stored Mathematica wall (s) | Control / new / Mathematica instructions (billions) |
| ---: | ---: | ---: | ---: | ---: |
| 160 | 0.0234 | 0.0248 | 0.0400 | 0.323 / 0.295 / 0.459 |
| 240 | 0.0577 | 0.0475 | 0.0840 | 0.741 / 0.651 / 0.930 |
| 320 | 0.109 | 0.0844 | 0.177 | 1.470 / 1.269 / 1.938 |
| 480 | 5.101 | 0.277 | 1.112 | 58.938 / 4.190 / 2.886 |

These timings show a wall-time lead at 480, not an instruction lead over
Mathematica there. The smallest row's wall median rose slightly despite
lower instructions. Larger exact controls at sizes 720 and 900 completed
in 1.228 s and 1.476 s respectively on the new build; both are still
slower than the separate stored observations of 0.463 s and 0.986 s.

| Fit range | Wall slope (Verin / Mathematica) | Instruction slope (Verin / Mathematica) |
| --- | ---: | ---: |
| 160, 240, 320, original report | 2.92 / 2.12 | 2.87 / 2.06 |
| 160, 240, 320, current-main control | 2.22 / 2.12 | 2.18 / 2.06 |
| 160, 240, 320, new Verin | 1.76 / 2.12 | 2.10 / 2.06 |
| 240, 320, 480, new Verin | 2.57 / 3.78 | 2.70 / 1.59 |

## Reproduction

The benchmark uses a release build, fresh processes, no warm-up, and a
10 s process cap. Operation elapsed time excludes output construction
outside the measured call. Check the complete product coefficient by
coefficient, and compare factor degrees and multiplicities to the
independent reference. The cap, if reached, contributes no timing sample.

```sh
just bench-mathematica sweeps --limit 10 --verin-timeout 10 --stop 10 \
    --point factor_univariate:160 --point factor_univariate:240 \
    --point factor_univariate:320 --point factor_univariate:480 \
    --store target/univariate-factor-scaling.json
```

The refit uses the same three-point log-log routine as the original
scaling report. A fit on 160, 240, and 320 compares the same rungs as the
original report; a second fit includes the newly checked Verin point at
480. The stored 480 Mathematica point came from the later anchor run, so
that second fit is local to these observations, not an asymptotic claim.
