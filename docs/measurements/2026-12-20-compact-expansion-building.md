# Constructing canonical expansion terms in one pass

The wide integer builder already knows the order of each term's factors. It now encodes that order while building the factors, uses a machine-word sort key when the exponent bounds permit it, and looks up recently used integer coefficients in a bounded local table. The coefficient's full value is checked on every cache hit. The general builder still handles unsuitable inputs.

## Sparse expansion

Release builds, result cache off, one worker. Three alternating rounds against the same packed-product implementation, with one sample per round at sizes 10 and 14 and three warm samples per round at sizes 6 and 8. The timed expansion excludes setup and checking. Every result passed exact evaluation at the supplied point against the product of the original powers. Mathematica 15.0.0 numbers are the latest stored checked references, not new paired readings.

| Size | Before wall (ms) | After wall (ms) | Stored Mathematica wall (ms) | Before instructions | After instructions | After / Mathematica instructions |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 49.387 | 43.858 | 46.345 | 508,880,901 | 456,084,462 | 0.448× |
| 8 | 323.216 | 312.475 | 317.218 | 2,814,459,542 | 2,580,728,854 | 0.403× |
| 10 | 1,264.749 | 1,255.757 | 1,436.828 | 10,900,005,973 | 10,161,239,915 | 0.352× |
| 14 | 15,449.392 | 13,406.125 | 20,414.864 | 94,854,537,820 | 87,605,429,966 | 0.298× |

Size 8's ranges overlap both the baseline and the stored Mathematica range, so the lower median does not establish a clear clock lead. The packed-product baseline itself is below the latest stored Mathematica medians at sizes 10 and 14. At size 16, a separate exact streaming check finished within the 150 s process limit (42,003 ms of timed expansion, 216.9 billion instructions); the usual untimed substitution checker exceeded the process limit. The size-16 Mathematica clock comes from a previously unmatched run, so this is not a checked pair.

| Size | Timed CPU ms before → after | Process peak RSS GiB before → after | Process peak footprint GiB before → after |
|---:|---:|---:|---:|
| 6 | 51.579 → 45.596 | 0.064 → 0.056 | 0.061 → 0.053 |
| 8 | 317.378 → 318.204 | 0.361 → 0.347 | 0.344 → 0.328 |
| 10 | 1,276.130 → 1,255.787 | 1.306 → 1.265 | 1.304 → 1.263 |
| 14 | 15,097.097 → 13,260.353 | 7.225 → 8.285 | 9.708 → 9.421 |

RSS and footprint are process high-water marks and include setup and answer checking. At size 14, peak footprint and page reclaims fell, but observed maximum resident memory rose; the data do not show a uniform reduction in resident memory. In three additional timing-only pairs (no point check), median size-14 peak RSS was 7.91 → 8.08 GiB, and peak footprint was 9.70 → 9.42 GiB. Median timed wall was 14.88 → 13.03 s. The engine-accounted peak during the expansion was unchanged at 5.84 GiB. Sampling showed substantial time in call interning (including fact construction, hash-table growth and arena allocation) while rebuilding expanded terms.

Pre-sizing the two sort buffers from the existing eligibility scan avoids repeated moves of their records as the result grows. In three alternating size-14 timing-only pairs against the compact builder above, median wall moved from 15.70 to 13.17 s, peak footprint from 9.42 to 9.19 GiB, and page reclaims from 1,019,901 to 761,771. RSS readings varied widely and the candidate median was higher, so this is not evidence of an RSS reduction. Size 8 moved from 352 to 272 ms, but runs were noisy; size 6 was inconclusive. Separate size-6, -8, and -14 checks on the pre-sized variant passed exact evaluation.

## Mathematica CPU time

A separate three-sample probe of the stored sparse expressions used the same 120 s bound and took Darwin kernel-process user and system CPU counters immediately around `AbsoluteTiming`. Setup and answer checking are excluded, as in the original benchmarks. These diagnostic timings do not replace the stored checked references.

| Size | Mathematica CPU ms | Mathematica wall ms | Median CPU / wall |
|---:|---:|---:|---:|
| 6 | 68.051 | 46.061 | 1.489× |
| 8 | 470.752 | 334.811 | 1.406× |
| 10 | 2,436.680 | 1,686.284 | 1.445× |
| 14 | 23,654.195 | 16,868.526 | 1.445× |

The CPU/wall column takes the median of per-sample ratios. The kernel used more than one CPU's worth of time at each size; this does not count individual worker threads or separate helpers from expansion work. No exited-child CPU time was recorded. At size 14 the kernel's lifetime peak physical footprint was 3.27 GiB, versus Verin's 9.42 GiB timing-only process footprint. Both include process setup and use physical footprint, not RSS. The separate one-worker Verin size-14 timing-only run used a median 12.69 s CPU in 13.03 s wall.

Targeted verification: 258 regular tests and 46 slow tests in `verin-algebra` and `verin-polynomials`; Clippy on `verin-algebra` and its targets. The wide signed expansion test checks canonical construction with both short and long factor keys.
