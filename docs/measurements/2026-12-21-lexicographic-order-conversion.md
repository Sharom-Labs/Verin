# Near-second screening for expansion, series, limits, and Gröbner bases

The release control was `32f746b0`. The screen selected sizes from the
[stored sweeps](../../benchmarks/mathematica/sweeps.json), the
[near-second screen](2026-12-20-near-second-scaling.md), and the earlier
[basis comparisons](2026-12-21-exact-lifting-and-bases.md), then reran
Verin rather than treating its older timings as current. Any fresh engine
call had a five-second cap. A cutoff is not a runtime measurement. The
reported Verin clock covers the operation; its process cap includes input
and output. Mathematica references use 15.0.0. This screen does not cover
polynomial-system solving.

## Target selection

Lexicographic Katsura is the first scaling gap. At size 6 the control
finished in 0.812 s against a stored 1.098 s, but its local elapsed slope
was 15.83 against 11.00. Its instruction slope was 15.94; the fresh
comparison below supplies the missing Mathematica instruction count at
size 6. A lead at the target size does not close a scaling gap.

Other near-second candidates, from closest to largest wall-time lead
against their anchor reference:

| Other candidate | Size | Verin / Mathematica wall (s) | Screen verdict |
| --- | ---: | ---: | --- |
| Sparse expansion | 10 | 1.182 / 1.360 | Closest raw wall times; slopes 5.90 / 6.47 elapsed and 5.83 / 6.45 instructions at 6, 8, 10 |
| Expansion call loop | 50,000 | 0.173 / 0.853 | Stored fixed anchor; no paired local slope inferred |
| Plane-curve Gröbner basis | 15 | 0.074 / 0.750 | Nonmonotonic around the anchor; do not extrapolate |
| Dense expansion | 110 | 0.107 / 1.171 stored | The capped recheck gave 0.246 s on the reference; 80, 100, 110 slopes were 3.47 / 3.24 elapsed and 3.01 / 3.03 instructions |
| Fateman expansion | 17 | 0.085 / 1.192 | Fresh capped reference brackets the target; not a checked slope loss |
| Exponential-of-sine series | 480 | 0.024 / 0.629 | Reference brackets the band; 320, 480, 640 slopes 2.55 / 3.29 elapsed and 2.54 / 3.04 instructions |
| Log-quotient series | 960 | 0.017 / 0.778 | Earlier control loss did not persist |
| Tangent series | 480 | 0.017 / 0.792 | 320, 480, 640 slopes 2.54 / 3.61 elapsed and 2.47 / 2.98 instructions |
| Radical-sum limit | 144 | 0.00037 / 0.894 stored | Fresh reference was 0.275 s; capped 64, 96, 144 slopes 0.87 / 0.91 elapsed and 0.96 / 1.11 instructions |

Lexicographic cyclic at size 6 was 0.201 / 1.704 s, outside the nominal
0.75–1.5 s selection band. The graded Katsura ladder jumps from 0.313 to
1.979 s on the reference between 6 and 7; the control slopes were lower
on both metrics over 5–7 (12.19 / 12.33 elapsed, 12.49 / 13.13 instructions).
The Taylor-remainder ladders did not have a completed reference point in the
band; Gruntz's suite consists of unrelated indexed inputs, all below 0.45 s
in the stored reference. These classifications describe the measured rungs, not global speed
claims.

## Exact modular order conversion

The first candidate replaced the wide fraction-free Krylov solve with
prime images and derivative-weighted coordinates. A projected common
denominator and balanced CRT recovered the wide unweighted coordinates.
The control and first candidate returned identical bases, and the
Mathematica comparison independently checked each basis. Each Verin
cell below is the median of six measurements from an interleaved order;
the Mathematica cell is the one checked call at that size.

| Katsura size | Control wall | First candidate wall | Mathematica wall | Control instructions | First candidate instructions | Mathematica instructions |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 1.97 ms | 1.53 ms | 25.54 ms | 14.70 M | 14.74 M | 153.54 M |
| 5 | 25.90 ms | 19.75 ms | 176.63 ms | 266.07 M | 233.05 M | 1.253 B |
| 6 | 1.260 s | 0.283 s | 1.800 s | 9.970 B | 3.027 B | 14.675 B |
| Local log–log slope, 4–6 | 15.78 | 12.82 | 10.43 | 15.96 | 13.10 | 11.18 |

The candidate is faster at size 6, but **the slope gap remains open**.
The reference wall clock shifted relative to the stored sweep without a
corresponding order-of-magnitude change in instructions. Both metrics
are needed.

The wide shape-position path keeps the same exact contract. A nonsingular
prime image proves the Krylov columns independent; direct substitution
then certifies the elimination polynomial. The derivative-weighted
coordinates are smaller and are checked by exact graded reduction. Only
primes where the quotient's multiplication and the coordinates specialize,
and where the derivative is invertible, are used for unweighting. A pair
of projections guesses a common denominator, not a proof. For the result
to be accepted, each cleared Krylov residual must be divisible by the
product of the lifting primes and its absolute bound must fall below that
product. Otherwise the existing fraction-free path can still produce the
basis, including for quotients with multiplicities.

The later implementation batches Euclidean quotient steps and CRT
cofactors, avoids full integer division when folding the cofactor sums,
and processes independent field images and CRT columns in deterministic
blocks under the computation's thread budget. None of those decisions
use the coefficient values or size labels of a named benchmark.

## Final capped comparison

The final order-conversion code was measured on base `6e5542a3`, before
rebasing. Each Verin cell is the median of six cold release calls per build
with the default two-thread budget, alternating order with the result
cache disabled. Each Mathematica cell is the median of three completed
checked calls with its system cache cleared. Suspended kernel calls were retried,
not counted as timings or size caps. Counts are retired instructions with
the measurement floors subtracted. The log–log slopes are least-squares
fits over the listed sizes. The control and candidate returned exactly the
same bases; separately, Mathematica agreed after making each row monic.

| Katsura lex size | Control wall | Candidate wall | Mathematica wall | Control instructions | Candidate instructions | Mathematica instructions |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 1.301 ms | 1.382 ms | 11.758 ms | 14.776 M | 14.828 M | 134.948 M |
| 5 | 26.265 ms | 13.706 ms | 113.042 ms | 269.275 M | 149.800 M | 1.262 B |
| 6 | 861.181 ms | 107.194 ms | 1.182 s | 9.908 B | 1.496 B | 14.695 B |
| Local slope, 4–6 | 15.92 | **10.71** | 11.33 | 15.94 | **11.34** | 11.51 |

Size 6 is 8.0× faster than the control and retires 6.6× fewer instructions.
The candidate also has the lower slope on both metrics when comparing just
sizes 5 and 6: 11.28 versus 12.88 for elapsed time and 12.62 versus 13.47
for instructions. The stored Mathematica wall slope is 11.00, and pairing
the stored size-4 and size-5 instruction counts with the published size-6
count (14.708 B) gives 11.51. The fresh and stored slopes both support
closing this *local* gap; they do not imply a slope beyond size 6.

Unchanged-path checks also returned identical bases: cyclic lex at sizes
5 and 6 and graded Katsura at size 6. Control → candidate medians were
2.705 → 2.684 ms and 28.603 → 28.486 M instructions for cyclic 5;
208.387 → 210.676 ms and 2.573 → 2.563 B instructions for cyclic 6;
and 46.660 → 46.635 ms and 690.762 → 677.934 M instructions for graded
Katsura 6. This does not close the separate cyclic lex slope.

## Sparse quotient recheck

A quotient of dimension 32 can still have a sparse Krylov matrix. On the
nonmonic triangular regression, the modular setup and certification were
much more expensive than exact elimination, which skips zero elimination
entries. Modular conversion now requires more than two nonzeros per
coefficient column on average, in addition to the dimension and variable
count checks. The sparse case keeps the existing exact solver.

Against `f507eed6`, the nonmonic regression passed in both builds. Medians
from 16 interleaved fresh test processes per build were:

| Regular test metric | Control | Sparse-aware candidate |
| --- | ---: | ---: |
| Wall time | 0.285 ms | 0.295 ms |
| Retired instructions | 3.278 M | 3.318 M |
| Allocations | 998 | 999 |
| Peak heap | 194,400 B | 194,400 B |

The release Katsura recheck used six interleaved cold calls per build at
each size, a five-second per-call cap, and the same two-thread budget.
The exact bases agreed at all three sizes. Instruction counts subtract
the measurement floor. These wall times describe this pair only; the
release calls ran at background priority, unlike the earlier comparison.

| Katsura lex size | Control wall | Sparse-aware wall | Control instructions | Sparse-aware instructions |
| --- | ---: | ---: | ---: | ---: |
| 4 | 4.081 ms | 3.990 ms | 14.771 M | 14.477 M |
| 5 | 65.176 ms | 48.228 ms | 267.626 M | 149.098 M |
| 6 | 2.723 s | 0.384 s | 9.928 B | 1.501 B |
| Local log–log slope, 4–6 | 15.91 | 11.26 | 15.94 | 11.41 |

The gate regression is back below 1 ms without losing the large-case
instruction reduction: size 6 still retires 6.6× fewer instructions.

## Katsura 7 under the process cap

The wider shape-position conversion specializes the sparse quotient action
before generating Krylov columns in each 61-bit field. Exact powers are
only needed once, for the existing certificate. After recovering the
compact derivative-weighted coordinates, phase two uses blocked residue
sums, balanced CRT, and a projected denominator. If the projection
cancels a factor needed by an individual row, asymmetric rational
reconstruction proposes the missing factor from the lifted residues.
Rescaling preserves the field congruences; acceptance still requires the
exact residual height bound. If it cannot be met, conversion falls back.

Four cold release calls, with two threads and the result cache disabled,
completed under the five-second process deadline at normal priority. The
operation took 1.18–1.36 s (median 1.25 s) and retired a median 22.05 B
instructions after the counter floor. The first process took 1.69 s
including serialization of the full 9.7 MB exact basis. The full basis
matched the preceding candidate; the regression also checks that its
reductions give the independently computed ideal at two good primes.
Katsura 6 and cyclic lex 5 and 6 preserved their exact bases. A
background-priority size-7 attempt on the same build hit the cap under
concurrent load, so these timings describe the normal-priority run only.
There is no measured Mathematica size-7 reference.
