# Word-sized remainders in the machine extended GCD

Gaussian-integer polynomial GCD spends time in modular inverses. The
extended Euclidean loop kept remainders and Bézout coefficients in the
same wide type, even though each remainder is at most the larger input.
Keep the remainders and quotient in one word; widen the quotient only for
the signed coefficient updates. The quotient sequence and returned
coefficients are unchanged.

Paired release instruction counts against `141d325d`, five process pairs
with nine repetitions per process. Only CAS work is counted. The global
A/A median absolute log ratio was 0.0047; the per-workload noise checks
found no slowdown in the 45 GCD, factorization, and Gröbner workloads
selected for this comparison. No reference systems were rerun.

| `TimeGCD_GaussInt.time_op` input | Before | After | Change |
| ---: | ---: | ---: | ---: |
| 0 | 9,583,059 | 8,275,246 | −13.65% |
| 1 | 9,074,093 | 7,117,866 | −21.56% |
| 2 | 8,875,906 | 7,028,446 | −20.81% |
| 3 | 9,538,887 | 7,487,039 | −21.51% |
| 4 | 9,538,571 | 7,486,763 | −21.51% |
| 5 | 9,495,138 | 7,454,416 | −21.49% |
| 6 | 9,607,293 | 7,561,641 | −21.29% |
| 7 | 9,567,215 | 7,454,025 | −22.09% |
| 8 | 9,499,627 | 7,434,414 | −21.74% |
