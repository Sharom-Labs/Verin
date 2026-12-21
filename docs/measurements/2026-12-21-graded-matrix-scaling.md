# Scaling the exact graded Gröbner matrix route

Control: `4feb52fc`. The inputs are the Cyclic and Katsura families in
[`just/mathematica_inputs.py`](../../just/mathematica_inputs.py), in the
same variable order, over the rationals with graded reverse lexicographic
order. Katsura 10 has eleven variables; its modular matrices use one
additional variable to homogenize.

## What changes

- Split a large same-degree symbolic closure and return deferred pairs to
  the pending queue before updating the basis. The pair criteria can still
  discard deferred work. The column and entry targets size a batch; they
  do not reject a degree or even a single large pair. A closure that cannot
  be represented by the packed kernel can still use the sparse route, and
  an interrupted operation propagates its limit rather than starting over.
- Keep a compact slab of 32-bit column positions, one packed word per
  learned monomial, and no separate numerical copy of old pivots. Prefer
  shorter shifted reducers. For each target, scan only up to the furthest
  column reached; consuming a column also clears the slot for the next
  target. Accumulate modular scatter updates in a word and reduce as
  needed: a slot below `2^63` plus a product below `2^62` fits in `u64`.
- Cache useful emitting plans up to a working-set target, rebuilding
  uncached plans without dropping the learned sequence. Neither the trace
  cache nor a fixed limit on the number of terms, images, or accumulated
  basis elements determines when to switch algorithms. The reconstruction
  can also restart with a longer window and independent images if a bad
  prime poisoned the earlier prefix.
- Verify exact targets against the same immutable shifted reducers. Large
  batches can reuse a plan across workers; the small cases and calls with
  a memory limit use a single scratch row. A machine-word fast path for
  signed coefficient updates uses checked `i128` addition and falls back to
  exact integers when a value does not fit.

The acceptance proof is unchanged. Every modular pivot was constructed
from actual generator multiples. The lifted basis has to reduce the input
and pass exact S-pair checks. In each homogeneous degree the verified
inclusion and the rank comparison at the witness prime then give equality
of the ideals. No modular agreement or timeout counts as certification.

## Where Katsura 10 spends time

At degree 8 the previous route could return to exact sparse Buchberger
without finishing its first image; it did not return a basis in 360 s.
In a diagnostic run of the new batching and slab, degree 8 finished in
five batches. The table gives the first prime only, summing the time to
plan and eliminate each batch at that degree. Peak slab is four bytes per
column reference in its largest batch; it excludes the symbolic index, coefficients, scratch
rows, and learned data. Phase clocks are diagnostic, not paired wall times.

| Degree | Batches | Peak slab (MiB) | Matrix time (s) |
| ---: | ---: | ---: | ---: |
| 3 | 1 | 0.01 | <0.001 |
| 4 | 1 | 0.14 | 0.003 |
| 5 | 2 | 0.97 | 0.049 |
| 6 | 3 | 2.50 | 0.413 |
| 7 | 5 | 5.31 | 2.174 |
| 8 | 5 | 8.93 | 2.293 |
| 9 | 3 | 11.68 | 3.422 |
| 10 | 2 | 13.24 | 1.658 |
| 11 | 1 | 12.12 | 0.509 |
| 12 | 1 | 9.68 | 0.131 |

Two serial diagnostic builds agreed on all 537 returned polynomials. One
spent 297 of 375 s in the exact certificate, including about 90 s at
degree 8 and 94 s at degree 9. The largest remaining cost is the exact
proof rather than the original symbolic cutoff.

Cyclic 8 exercised the split path: degree 16 took 16 batches and 2.12 s
in the first-prime diagnostic. An indivisible batch used 3,758,113 column
references (14.34 MiB), above the working-set target, but was allowed
through. A release stack sample after the modular phase showed exact
S-pair verification. A sample of the control before its deadline showed sparse
Buchberger. The serial diagnostic spent 658 of 776 s in the exact
certificate.

## Paired release measurements

The same optimized operation, inputs, and dependencies were used on both
sides, with the engine cache disabled. The clock excludes input assembly
and output serialization. Retired instructions subtract the counter read
floor and sum work across the process. Both sides use the default
two-thread budget. Small-input results are medians of alternating-order
pairs; a workload stopped by its deadline is not a completed measurement.

| Input | Pairs | Basis rows | Wall s, control → candidate | Billion instructions, control → candidate | Stored Mathematica |
| --- | ---: | ---: | ---: | ---: | --- |
| Cyclic 6 | 9 | 45 | 0.02105 → 0.02193 | 0.29727 → 0.25122 | 0.13906 s / 2.224 B |
| Cyclic 7 | 3 | 209 | 5.559 → 4.277 | 69.803 → 68.350 | 120 s cap / no count |
| Cyclic 8 | 1 | 372 | 360.061 (cap) → 549.397 | 5,028.09 (at cap) → 8,659.07 | 600.41 s cap / 675.69 B at cap |
| Katsura 10 | 1 | 537 | 360.005 (cap) → 264.658 | 4,448.59 (at cap) → 4,925.93 | 900.35 s cap / 1,181.76 B at cap |

Cyclic 6 retired 15.5% fewer instructions than the paired control, also
below the 0.281 B before the [small regression](2026-12-21-fused-graded-certificate.md#measurements).
Cyclic 7 retired 2.1% fewer. All completed pairs returned byte-identical
integer bases, including every exponent and coefficient. Cyclic 7 also
matches the complete stored Singular reference after monic normalization
(209 polynomials, 27,187 terms). Mathematica's Cyclic 6 number is from
[`sweeps.json`](../../benchmarks/mathematica/sweeps.json); its historical
Cyclic 7 cap is from the [wall-gap report](2026-12-20-mathematica-wall-gaps.md#unrankable-cases).

The stored sweep did not have rows for Cyclic 8 or Katsura 10. New local
Mathematica 15.0.0 observations used its default `GroebnerBasis` method
with `DegreeReverseLexicographic`, one measured call per case, and kept
the deadline outcome and counters. Likewise a new Cyclic 7 run at a 180 s
nominal cap returned no basis (218.54 s observed, 73.387 B instructions).
These reference runs are not simultaneous pairs or exact speedup ratios.
An instruction count on either side of a timeout is work charged before
cancellation, not the count needed to finish.

Katsura 10 finished below the previous 360 s deadline. The complete
537-polynomial, 383,467-term basis matched both serial diagnostics
byte-for-byte. The final run's peak resident set was 644 MiB; its peak
physical footprint was 340 MiB. These whole-process counters are not the
slab sizes in the degree table.

Cyclic 8 finished with 372 polynomials and 93,503 terms. It used a peak
resident set of 1,619 MiB and a peak physical footprint of 621 MiB. The
complete basis was byte-identical to the serial diagnostic. The control
had no result at its earlier cap, so its data do not establish
how long the control would take to finish. The capped Mathematica call
also did not return a basis.
Singular 4.4.1 independently computed the entire Cyclic 8 basis modulo
1,000,000,007. After monic normalization all 372 polynomials and all
93,503 terms agreed with the image of the rational answer. This is an
independent cross-check, not the proof of the rational answer.

## Verification

The polynomial suite passed all 190 tests, including the slow tier and
an exact full-basis comparison for Cyclic 7 with one and two workers.
The calibrated regular polynomial run passed 141 tests without a budget
failure. The dependent checks passed: 101 solving tests, 133 regular
algebra tests, 59 regular C tests and the compiled C example, and 125
Python tests against the rebuilt extension. Workspace formatting and
all-target Clippy with warnings denied passed for the changed crate.
