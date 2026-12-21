# Follow-up on symbolic scaling losses

This follows the [limits, bases, and solving pass](2026-12-21-limits-bases-solving-scaling.md).
No Mathematica calls were made. All comparison numbers are stored
Mathematica 15.0.0 measurements. The Verin medians below use three
alternating cold samples per revision, with the result cache off. Time
excludes setup, checking, and printing; instructions subtract the
counter-read floor. The primary measurements use the benchmark's usual
background priority. Separate normal-priority Verin-only repeats help
separate clock sensitivity from changes in the amount of work. They are
not fresh wall-time pairs with Mathematica. The measured revisions were
`96004f53` (basis control), `53833a60` (solver control), and
`50464787` (candidate).

The previous checked wall losses ranked by ratio were curve 10 (11.9×),
cyclic lex 6 (4.9×), cyclic graded 6 (2.8×), curve 14 (2.4×), curve 12
(2.0×), curve 8 (1.3×), and Katsura lex 6 (1.1×). Neighboring rungs and
Katsura solving were retained as controls, and wall-only reversals were
rechecked instead of treating a single clock reading as an algorithmic
regression.

## Plane curves

The digit lift already proves that a candidate relation vanishes modulo
its prime power. On a dense row, reconstruct only enough individual
fractions to propose a common denominator. Center the scaled residues.
If the sum of the absolute coefficient bounds of the substituted terms
is strictly below the modulus, the substituted polynomial must vanish
as an integer polynomial. Otherwise refine the denominator, try the
existing individual reconstructions, or take the multi-prime fallback.
Individual reconstructions are verified by multiplying the exact columns
already prepared for digit lifting. The bound is a proof, not a
heuristic acceptance test. Small graphs also skip digit lifting when
there are too few independent columns for it to pay off.

| Size | Wall seconds: before → after / Mathematica | Instructions (millions): before → after / Mathematica |
|---:|---:|---:|
| 14 | 6.982 → 1.633 / 1.802 | 24,828 → 5,389 / 6,925 |
| 12 | 1.656 → 0.478 / 0.470 | 5,513 → 1,565 / 2,254 |
| 6 | 0.0490 → 0.00266 / 0.00508 | 158 → 11.6 / 29.6 |
| 10 | 0.285 → 0.0720 / 0.129 | 938 → 217 / 675 |
| 11 | 0.113 → 0.0802 / 0.0513 | 355 → 252 / 322 |
| 13 | 0.259 → 0.126 / 0.194 | 1,018 → 558 / 717 |
| 15 | 0.871 → 0.373 / 0.750 | 2,990 → 1,299 / 2,157 |
| 8 | 0.0445 → 0.0348 / 0.0439 | 154 → 110 / 170 |

Both revisions' full reduced bases matched the stored exact bases at
sizes 8 and 10–15; both returned the same exact basis at 6, which also
has an independent ideal-containment test. At size 14 even the slowest
candidate sample (1.692 s) was below the stored 1.802 s observation.
Size 12's background clock range straddled the reference. Size 11 still
lost on the background clock, but both now retire fewer instructions
than Mathematica. The final normal-priority medians were 14.5 ms and
91.5 ms at 11 and 12 respectively, with stable instruction counts in
both priority settings.

Over sizes 13–15, the three-point log–log fits are **8.92 → 7.93 / 9.70**
on elapsed time and **7.97 → 6.21 / 7.98** on instructions (before → after /
Mathematica). Both engines still peak at 14 in this window; these are not
asymptotic growth rates.

## Basis order and solving

Finite-quotient normal forms with many coordinates now add scaled
integer columns using one common denominator per column. The solver
checks for a pure leading power of each variable in its existing lex
basis rather than finding a second basis just to test dimension, and
reuses the parsed rows when constructing the solutions. Neither change
alters the ideal, the prescribed coordinate domains, or the exact
arithmetic used to return solutions.

| Case | Wall seconds: before → after / Mathematica | Instructions (millions): before → after / Mathematica |
|---|---:|---:|
| Cyclic 6, lex | 12.004 → 1.480 / 1.704 | 25,054 → 3,912 / 7,444 |
| Cyclic 5, lex | 0.0176 → 0.0111 / 0.109 | 48.6 → 28.7 / 381 |
| Cyclic 6, graded | 0.470 → 0.436 / 0.139 | 1,636 → 1,642 / 2,224 |
| Katsura 8, graded | 30.85 → 27.14 / 20.76 | 89,637 → 90,339 / 203,623 |
| Katsura 6, lex | 3.389 → 3.859 / 3.509 | 11,635 → 11,624 / 14,708 |
| Katsura solve 4 | 0.0905 → 0.0958 / 0.0774 | 251 → 241 / 454 |
| Projection and lift 210 | 0.0624 → 0.0464 / 1.154 | 227 → 132 / 5,433 |
| Quadratic fibres 210 | 0.199 → 0.151 / 1.549 | 605 → 445 / 5,714 |

The cyclic lex size-6 control was allowed to finish so a prior process
cap did not masquerade as a timed observation. The basis pairs checked
the full returned basis against the earlier checked Verin output. The
solving control includes the basis changes but not the solver's basis
reuse; all solution sets matched it. Small projection and fibre controls
also matched and stayed below the stored clocks (under 0.6 ms in Verin).

Graded cyclic, both Katsura basis cases, and Katsura solve still have
background wall medians above these stored observations, but retire
fewer instructions. Normal-priority Verin medians were 0.112 s, 6.233 s,
0.860 s, and 0.0179 s respectively, with materially unchanged instruction
counts. The [earlier live replay](2026-12-20-live-sweep-replay.md) also
put graded cyclic 6 at 0.110 s against a simultaneously checked 0.149 s.
The [older stored Katsura lex gap](2026-12-20-mathematica-wall-gaps.md)
used a different 1.098 s observation; even that clock is above all three
normal-priority repeats here, but below all three background repeats.
There is no scheduling-independent wall-time win established for these
rows. The priority contrast is larger than the changes in retired work. In
four A/B rounds on the same executable, changing only launch priority
shifted graded cyclic 6 from 568 to 115 ms, curve 11 from 79.5 to
14.3 ms, and Katsura solve 4 from 89.4 to 17.6 ms. All three instruction
medians stayed within 1%; every output was identical. Whole-process CPU
time also fell, so wall descheduling alone does not explain the gap.

More frequent coefficient-content removal, tail refresh on the first
graded attempt, and selecting divisors by multiplication cost earlier
in the reduction did not lower instructions on graded cyclic 6. A
specialized first-prime row cancellation used more instructions on the
large curve rows. Those variants were not retained. A separate
[exact lifting and basis follow-up](2026-12-21-exact-lifting-and-bases.md)
reprofiles these cases and records checked timings on the later branch.

## Expansion, series, and limits

The dense expansion process cap was already addressed by the
[exact fingerprint](2026-12-20-dense-expansion-fingerprint.md) and
[coefficient-order](2026-12-20-dense-expansion-coefficient-order.md)
changes. The [packed product](2026-12-20-wide-packed-products.md) and
[compact output](2026-12-20-compact-expansion-building.md) reports cover
Fateman 30 and the wide sparse rows; the
[direct affine path](2026-12-20-small-affine-expansion.md) covers the
100,000-call overhead case. The original sparse size-16 reference did
not have a checked Verin counterpart. The
[sparse expansion follow-up](2026-12-21-wide-sparse-expansion.md)
reports a newer stored jointly checked reference and exact
control/candidate pairs. Fateman 35 and 40 still have no completed
Mathematica measurements in the reports.

The small sparse boundary was rechecked by exact evaluation of the
expanded result and independent integer evaluation of the original
powers. At 6 and 8 the final normal-priority medians were 47.1 and
323.7 ms versus stored 46.3 and 317.2 ms; the observed Verin ranges
straddle those reference medians. Instructions were 486 M and 2,729 M
versus approximately 1,017 M and 6,400 M. At 10 the final median was
1.322 s versus the stored 1.437 s. No expansion change is justified by
the very small residual wall differences at 6 and 8 alone.

The [short-denominator series recurrence](2026-12-20-log-quotient-recurrence.md)
has already removed the projected log-quotient crossover through the
largest checked order, 1920. The named series and limit workload pass
and all checked limit rungs in the near-second pass have no known
remaining loss. A Mathematica time cap, or an unconfirmed answer, is
not a measured loss for either engine.
