# Exact matrix follow-up at and past the one-second anchor

## Corpus null space

At size 420, sampling the release process found the expensive part in the
exact residual check after modular reconstruction. Most engine samples in
that interval were in integer products and sums on wide numerators; the
profile included frequent allocations and frees. The matrix entries still
fit native words. The old check was allocating a wide product for each
term. The new check arranges the wide weights in contiguous signed digit
planes, bounds each word-sized dot product, and propagates carries between
planes. It checks the entire exact residual, not a sample or a modular
fingerprint. Input coefficients too wide for the bounded path keep the
integer check.

Cold, alternating release processes, median of three per side. Timings are
for the engine operation; RSS, page counts, and cycles cover the whole
process (including construction and printing with the result compared
byte-for-byte). The disk cache was off.

| Size | Before / after seconds | Before / after instructions | Before / after peak RSS |
| ---: | ---: | ---: | ---: |
| 216 | 0.156 / 0.062 | 2.146B / 1.043B | 37.7 / 37.4 MiB |
| 300 | 0.392 / 0.171 | 5.940B / 2.853B | 66.8 / 68.7 MiB |
| 420 | 1.127 / 0.536 | 18.175B / 8.951B | 122.3 / 125.7 MiB |

At 420, whole-process cycles fell from 3.65B to 2.14B. Reclaims rose from
8,309 to 8,860; page faults stayed at one or two. The working memory for
digit planes is extra, so this is not an RSS improvement. The sample and
counter changes point to eliminating allocators and wide temporaries in the
inner loop; they do not measure hardware cache misses. The previous study
reported 5.447 s for Verin and 0.885 s for Mathematica, so its wall-time
ratio should not be compared directly to this run's ratio: even the unchanged
baseline is much faster in this run.

The three-point log-log slopes at 216/300/420 were **2.97 → 3.25** for wall
and **3.21 → 3.23** for instructions. The win is a lower constant over these
sizes, not a claim of better asymptotic scaling.

## Future crossover checks

The same release build was run three times at each new size. The spectrum
was checked against the independently known shifted quintic factors, their
five distinct root indices per block, and the two integer roots per block.
The solve was checked against the independently constructed exact solution.
The table uses the largest three points per family for the new fit.

| Family | Fitted sizes | Verin seconds at those sizes | Verin wall slope | Verin instruction slope |
| --- | --- | --- | ---: | ---: |
| Suite algebraic spectrum | 168, 189, 210 | 0.599, 0.897, 1.118 | 2.81 | 2.60 |
| Suite LU solve | 1200, 1440, 2016 | 0.827, 1.451, 4.066 | 3.07 | 2.96 |

The spectrum at 189 is at 1.8× its original anchor; LU at 2016 is at 2.8×.
The spectrum at 210 peaked at about 27 MiB RSS, while the LU at 2016 peaked
at about 1.16 GiB. The latter includes loading a dense request; the slope is
for engine time, not for loading it. The earlier Mathematica wall fits were
2.42 (spectrum) and 2.22 (LU) over smaller sizes. Do not extrapolate those
fits to call a crossover: the fresh Wolfram comparison points must be
measured on the same run. The ladder now includes these larger sizes.
