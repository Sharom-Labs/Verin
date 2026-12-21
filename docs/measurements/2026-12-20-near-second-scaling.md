# Near-second scaling against Mathematica

We compared size sweeps against Mathematica 15.0.0 on an Apple M2. New
Verin samples used the release `sweep` executable from `dd7da76c`. The
pass preferred stored Mathematica observations in 0.75–1.5 seconds; it
probed missing sizes but did not rerun an existing timed size to select
an anchor. Checked historical pairs remained eligible for fits, so
some fits span more than one Verin revision. The two simplify ladders
reuse the [separate checked calibration](2026-12-20-simplification-gaps.md#shared-scaling-sweeps).

Every new engine invocation had a 10-second deadline. That deadline
covers the Verin process, including parsing and printing; it is not a
10-second lower bound on the timed operation. A cutoff or inconclusive
check contributes no paired timing to the fit. One measurement clock
charged startup, calls and verification, but not waiting for the shared
lock, building the executable, or generating inputs outside the lock.

## Results

The pass charged **955 of 3,600 seconds**. It assessed 49 sized
families: 31 reached the band, with 26 checked pairs, three Verin caps,
and two answers that could not be compared. There are 44 fits for each
metric. `solve_circles` reached 1.095 s at size 13, but Verin did not
return a checked complete finite set there. Shifted double angles are
also excluded at the anchor: the two answers disagree on the sampled
poles. Neither is a speed verdict.

| Family | Size | Verin / Mathematica seconds | Wall slopes (V/M) | Instruction slopes (V/M) | Closest fit risk |
| --- | ---: | ---: | ---: | ---: | --- |
| Dense expansion | 110 | cap / 1.171 | 7.18 / 2.25 | 7.38 / 2.92 | Already behind |
| Univariate factorization | 480 | cap / 1.112 | 2.92 / 2.12 | 2.87 / 2.06 | Already behind |
| Corpus null space | 420 | 5.447 / 0.885 | 3.65 / 2.95 | 3.06 / 3.18 | Already behind in wall time |
| Log-quotient series | 960 | 0.537 / 0.778 | 3.89 / 3.13 | 2.83 / 2.09 | Future, ×1.7 |
| Suite algebraic spectrum | 105 | 0.689 / 1.064 | 3.47 / 2.42 | 2.74 / 2.90 | Future, ×1.8 in wall time |
| Suite LU solve | 720 | 0.793 / 1.050 | 2.64 / 2.22 | 2.08 / 2.06 | Future, ×2.8 in wall time |

The expansion-loop reference illustrates why to keep both metrics. A
historical 100,000-call Wolfram point took 0.437 s, whereas the new
100,125-call point took 2.016 s with nearly the same instruction count
(5.692 vs. 5.704 billion). A fresh 50,000-call point was in band at
0.853 s. Do not infer a change of complexity from the old/new wall jump.

## What to investigate next

- **Dense expansion and random dense factorization** did not complete
  Verin's process within the cap at the chosen sizes. The earlier checked
  points are already behind and have steeper slopes in both metrics.
  **Dense univariate polynomial GCD** also hit the process cap at its
  24,300 anchor. Its fit uses smaller historical cases and still predicts
  a future crossover; profile setup, engine work and output independently
  before treating that cutoff as a measured arithmetic regression.
- **Exact null space and rank** lose on elapsed time at the lifted
  suite and corpus anchors, including a 6.2× corpus null-space gap.
  Their retired-instruction slopes mostly do not exceed Mathematica's;
  this is evidence to profile where wall time goes, not evidence that all
  four need a different asymptotic algorithm.
- **Log-quotient series, suite algebraic spectrum, and suite LU solve** are ahead at their anchors,
  but have the closest projected future crossings among the checked
  near-second pairs. The instruction and elapsed-time fits need not agree.
  Treat the ratio to the largest fitted size as the next check to run,
  not as an asymptotic prediction.

The complete per-family rank lists the chosen size and timing, the three
fitted sizes per metric, both slopes, and the crossover size. Its
ordering puts steeper fits already behind first, then future crossings by
relative distance from the fitted range. Qualitatively different results
(such as simplified expressions with different sampled domains) and
families without a safe near-second rung are shown, but not called speed
wins. See [the measurement design](../design/mathematica-comparison.md#size-scaling-and-the-one-second-comparison)
for the command; the local store and report for this pass are
`target/numeric-gaps/scaling-current.json` and `target/numeric-gaps/scaling-current.md`.
