# Balanced exact residues in polynomial transforms

The native field has modulus 65,537. Keep each transform coefficient in
`[-32768, 32768]`, so the product of two coefficients fits in a signed
32-bit word. Since `2^16 = -1` in the field, subtracting the upper half
of the product from the lower half and applying one correction gives a
balanced result. Butterfly sums and differences need at most one
correction. This lets the compiler vectorize the butterflies without a
wide multiplication or remainder in each lane. Canonical residues are
restored at the boundary. The other transform fields are unchanged.

## Five-second GCD comparisons

Control `bdc71017`, candidate `6f9395b5`. Three alternating fresh-process
pairs per size with the result cache off and no warm-up. All 36 timed
processes completed. Separate processes compared the full exact divisor
at every size; an independent polynomial driver also checked the exact
divisor and both cofactors at seven sizes. Times below are operation
medians, not process times.

| Size | Control → candidate (M instructions) | Control → candidate (s) |
|---:|---:|---:|
| 12,800 | 993 → 998 | 0.374 → 0.377 |
| 16,000 | 1,454 → 1,454 | 0.499 → 0.558 |
| 19,000 | 2,102 → 1,481 | 0.536 → 0.559 |
| 22,000 | 2,337 → 1,658 | 0.912 → 0.693 |
| 24,300 | 2,436 → 1,753 | 0.858 → 0.616 |
| 24,900 | 2,543 → 1,822 | 0.916 → 0.535 |

At size 24,300, the four transform changes together cut the count from
3.53B to 1.75B instructions. All five fresh Mathematica 15.0.0 pairs
completed with independently checked coefficients there. Verin and
Mathematica medians were 0.643 s and 0.605 s (1.06×); their respective
median instruction counts were 1.75B and 2.21B. Size 24,900 gave a similar
wall ratio (1.07×) in two completed pairs; a third Verin process capped.
The small wall differences at these upper rungs are not evidence of a
reliable winner. Size 16,000 still used the non-transform path and
remained slower in the same reference panel.
