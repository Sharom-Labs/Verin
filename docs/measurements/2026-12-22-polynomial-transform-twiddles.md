# Reuse native-field polynomial transform constants

The forward and inverse transforms use the same roots every time they
run at a given stage width. The native field has only sixteen widths.
Build each stage's root table on first use and share the immutable table
across products. Other transform fields retain their previous path. The
largest possible set of cached tables occupies just under 1 MiB in
coefficient storage; a run that uses only shorter stages allocates less.

## Five-second GCD comparisons

Control `211b361d`, candidate `6013c41`. Three alternating fresh-process
pairs, cache off and no warm-up. Timings are for GCD only; the watchdog
also covers input expansion and output. All timed invocations completed.
Separate capped invocations compared the entire printed GCD at all six
sizes. An isolated polynomial driver also independently checked the
planted divisor and both cofactors, coefficient for coefficient.

| Size | Control → candidate (M instructions) | Control → candidate (s) |
|---:|---:|---:|
| 12,800 | 994 → 993 | 0.288 → 0.317 |
| 16,000 | 1,450 → 1,449 | 0.610 → 0.567 |
| 19,000 | 2,281 → 2,103 | 0.565 → 0.437 |
| 22,000 | 2,520 → 2,337 | 0.889 → 0.790 |
| 24,300 | 2,618 → 2,435 | 0.995 → 0.752 |
| 24,900 | 2,732 → 2,540 | 0.983 → 0.855 |

At 24,300, all three transform changes together cut retired instructions
from 3.53B to 2.44B. Four out of five fresh Mathematica 15.0.0 pairs
completed and passed the coefficient-exact witness there; the fifth
reference call was censored. The wall medians of those completed pairs
were 0.568 s and 0.450 s (Verin/Mathematica 1.26×). This is not wall-time
parity, and differences between the earlier reference panels include
run-to-run timing variation.
