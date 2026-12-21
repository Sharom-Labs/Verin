# Dense univariate GCD at the ten-second cap

The [near-second comparison](2026-12-20-near-second-scaling.md) capped
Verin at sweep size 24,300: both inputs have degree 48,600, with a
known common factor of degree 24,300. The control still timed out when
we disabled the rational fingerprint and requested the printed GCD.

For these low-height dense inputs, the old packed-size cutoff sent the
operation to the general modular path. Extend the packed path within
separate bounds on degree and packed bits. It still certifies the
reconstructed divisor by exact division and falls back if it cannot
verify the reconstruction. With just the engine change and no
fingerprint, the capped case completed in 3.56 s including the printed
answer (2.44 s inside the operation timer).

The rational witness is also a material part of the process time. Use
only the existing `x` coordinate, since this is a univariate sweep, and
stream the powers for its exact value instead of keeping a large power
per term. Neither change alters the point at which the polynomial is
checked or the operation being timed.

At size 24,300, alternating control/candidate/candidate/control with the
same ten-second cap, exact witness and printed result gave:

| Build | Process elapsed | Operation elapsed | Retired instructions |
| --- | --- | --- | --- |
| Control (`1168afa1`) | Both capped | Not observed | Not observed |
| Candidate | 4.08, 5.56 s | 2.52, 3.32 s | 6.80, 6.78 billion |

The candidate's entire coefficient vector matched the planted factor,
and its exact rational evaluation matched an independent integer Horner
calculation in both runs. The same coefficient and witness checks also
passed at sizes 1,600, 7,200, 10,800 and 16,200. The stored Mathematica
15.0.0 observation at size 24,300 is 0.751 s and 2.21 billion instructions;
it was not rerun or promoted to a checked cross-engine pair here.
