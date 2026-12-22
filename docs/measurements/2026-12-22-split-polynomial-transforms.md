# Split oversized polynomial convolutions in the native transform field

The native field used by the wide GCD has transforms up to length 65,536.
A product just above that limit previously took two larger transforms
in separate fields and reconstructed the coefficients by CRT. When the
shorter input fits, split the longer input so the first convolution just
fills the native transform; compute the remaining block separately and
add it back at its coefficient offset. Each block is an exact linear
convolution. Products that do not fit in two blocks under this policy
keep the CRT fallback.

## Capped pairs against batched transforms

Control `331811a4`, candidate `211b361d`. Three alternating fresh-process
pairs per size; cache off, no warm-up, five-second watchdog. The wall
and retired-instruction medians cover GCD only. Every timed invocation
completed. Separate five-second candidate invocations checked every
printed coefficient independently against the planted divisor at all
six sizes.

| Size | Control → candidate (M instructions) | Control → candidate (s) |
|---:|---:|---:|
| 12,800 | 996 → 991 | 0.437 → 0.372 |
| 16,000 | 1,448 → 1,448 | 0.655 → 0.616 |
| 19,000 | 2,277 → 2,272 | 0.896 → 0.901 |
| 22,000 | 3,002 → 2,521 | 1.121 → 0.921 |
| 24,300 | 3,087 → 2,619 | 1.143 → 0.909 |
| 24,900 | 3,129 → 2,738 | 1.197 → 1.104 |

At 24,300 the instruction count is 15.2% lower than the already batched
path, and 26% lower than the control before either change. Two new
coefficient-exact Mathematica 15.0.0 pairs completed there, with a third
reference invocation suspended. Their per-engine wall medians were
0.788 s for Verin and 0.595 s for Mathematica (1.33×); the earlier
crossover-only panel measured 1.85×. This is a smaller gap, not parity.
The slow polynomial test also checks the exact divisor and both signed
cofactors at degrees on both sides of the transform-length boundary.
