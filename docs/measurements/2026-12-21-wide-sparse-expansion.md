# Sparse expansion: read each term and prepare each repeated factor once

Sampling the size-16 product showed two separate costs. Reading the two
already-expanded factors repeatedly merged each new term into a growing
polynomial. Building the result repeatedly looked up the same powers and
recomputed their content hashes and complex-domain facts.

For a wide sum in ordinary polynomial mode, the reader now collects
terms and normalizes once. It leaves root generators and anything the
flat reader cannot represent to the recursive path. The wide integer
builder prepares the hashes of its distinct powers and combines them
with the coefficient hash in canonical argument order. It uses that
path only for unsigned scalar complex factors without extra facts or
custom slots; the general canonical constructor remains available.
Small sums do not allocate either table.

## Paired measurements

One worker, release builds, result cache disabled, with input setup and
answer checking outside the timed expansion. Adjacent control and
candidate invocations alternate order between rounds. Reported
instructions subtract the counter-read floor. Both executables returned
the same evaluation, and for every sparse sample that value also agreed
with an independent exact integer evaluation of the original factors.
The Wolfram Engine 15.0.0 figures are stored observations, not new A/B
samples. The original size-16 comparison lacked a checked Verin answer,
but a later stored comparison checked both engines at the same point and
recorded 42.118 s and 842.9 B Mathematica instructions. No new
Mathematica runs were used.

| Sparse size | Wall seconds, control → candidate | Retired instructions (millions), control → candidate | Stored Mathematica wall seconds / instructions (millions) |
|---:|---:|---:|---:|
| 6 | 0.0469 → 0.0352 | 483 → 320 | 0.0463 / 1,017 |
| 8 | 0.287 → 0.234 | 2,696 → 1,671 | 0.317 / 6,400 |
| 12 | 5.136 → 3.223 | 31,303 → 19,160 | — |
| 14 | 13.697 → 11.854 | 87,952 → 54,698 | 20.415 / ≈294,000 |
| 16 | 40.284 → 35.718 | 213,011 → 134,936 | 42.118 / 842,917 |

Two cold pairs at normal priority. At 16 the candidate retired **37% fewer
instructions** than the control. Its range was 32.9–38.5 s, versus 39.6–41.0 s
for the control; both candidate samples were below the stored checked
Mathematica clock. This compares separate sessions, not a
scheduling-independent wall-time claim. In one background-priority
pair, the checked size-16 result took 219.2 → 89.5 s and retired
293.3 → 128.1 B instructions. That clock does **not** match the stored
reference. Its absolute time and the control's instruction count were
both substantially higher than in the normal-priority pairs.

In five alternating pairs of 15 samples at each size, sparse size 2
moved from 155 → 144 µs and 1.958 → 1.953 M instructions; size 4 stayed
at 3.71 ms and moved from 46.81 → 46.41 M instructions.

Dense and Fateman controls also passed independent exact point checks.
These are normal-priority medians of three cold pairs:

| Control | Wall milliseconds, control → candidate | Instructions (millions), control → candidate |
|---|---:|---:|
| Dense 20 | 1.686 → 1.585 | 7.70 → 7.63 |
| Dense 100 | 109.3 → 77.6 | 1,056 → 843 |
| Fateman 4 | 0.351 → 0.348 | 4.23 → 4.25 |
| Fateman 16 | 178.7 → 49.3 | 2,663 → 688 |

Verification: 268 regular tests across `verin-kernel`, `verin-algebra`,
and `verin-solving` with five instruction-count pairs per test, and both
slow wide expansion tests. Eleven isolated pairs of the largest apparent
small-test differences agreed to within noise or improved; no repeatable
instruction regression was found. Clippy passed on `verin-kernel` and
`verin-algebra` and their targets. Also passed 59 C tests, the compiled C
example, and 73 Python algebra and reachability tests after rebuilding
the extension.
