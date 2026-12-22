# Extending the certified narrow GCD crossover

The narrow packed image modulo 127 now gets first refusal up to 33,792
coefficients. The existing 27,648-coefficient crossover still picks
between the wider packed image and the transform when no narrow lift is
certified. The height, input balance, and packed-width limits are
unchanged. A colliding prime image is not accepted without exact
quotients.

## Where the crossover moves

Five alternating isolated pairs per size compare the previous cutoff
with an exploratory cutoff of 45,056 coefficients. Every pair completed
under five seconds, and each divisor and both cofactors matched in full.
The size in this table is the degree of the planted divisor; the input
length is about twice that. Ratios are medians of the five candidate to
control ratios. Rows beyond the adopted cutoff are exploratory only.

| Size | Instruction ratio | Wall ratio |
|---:|---:|---:|
| 14,000 | 0.594 | 0.766 |
| 14,800 | 0.634 | 0.845 |
| 16,000 | 0.696 | 0.681 |
| 16,800 | 0.633 | 1.016 |
| 17,600 | 0.704 | 1.002 |
| 18,000 | 0.728 | 0.876 |
| 18,400 | 0.750 | 0.665 |
| 18,800 | 0.800 | 0.787 |
| 19,200 | 0.804 | 1.129 |
| 20,000 | 0.845 | 1.102 |

The conservative cutoff captures the instruction and early elapsed
improvements without moving the crossover into the observed late
wall-time losses. At the margin, fewer instructions are not proof of
lower elapsed time.

A separate exact probe held the input degree at 32,000 and varied the
planted GCD degree (including a coprime pair) and coefficient height.
All 30 pairs recovered the independently constructed divisor and both
coprime cofactors. At low height the median instruction ratios were
0.415, 0.444, 0.539, and 0.702 for divisor degrees 0, 1,000, 8,000, and
24,000 respectively. The two higher-height controls stayed within
0.3% of the previous instruction count; neither changed dispatch.

## Public five-second pairs at the chosen cutoff

The public sweep used the same exact input on both binaries, with five
alternating fresh processes and the cache disabled. All 55 timed pairs
completed. Separate calls checked the complete printed divisor at all
eleven sizes. The instrumented interval includes expression conversion
and construction of the result, not parsing or printing the inputs.

| Size | Previous → new (M instructions) | Previous → new wall medians (ms) | Median paired wall ratio |
|---:|---:|---:|---:|
| 9,600 | 401 → 401 | 183 → 185 | 1.015 |
| 13,600 | 682 → 685 | 299 → 310 | 1.069 |
| 14,000 | 1,087 → 715 | 326 → 207 | 0.860 |
| 14,800 | 1,130 → 791 | 365 → 268 | 0.780 |
| 15,200 | 1,332 → 877 | 321 → 292 | 0.749 |
| 16,000 | 1,169 → 873 | 325 → 321 | 0.976 |
| 16,800 | 1,384 → 949 | 452 → 391 | 0.865 |
| 17,200 | 1,587 → 1,587 | 539 → 525 | 1.012 |
| 17,600 | 1,435 → 1,429 | 472 → 520 | 1.137 |
| 19,200 | 1,772 → 1,779 | 442 → 461 | 0.973 |
| 24,300 | 1,760 → 1,755 | 629 → 588 | 0.928 |

The changed sizes (14,000 through 16,800) retire 25–34% fewer
instructions. Dispatch is unchanged on both sides of that range; the
wall spread on those controls cautions against claiming a uniform
elapsed improvement from the instruction reductions.
