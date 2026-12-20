# Recheck of the nine unsuccessful Mathematica sweep pairs

The December 19 comparison had nine unsuccessful sweep pairs: five Verin
process timeouts, one Mathematica call timeout, and three rejected answer
checks. The six timeouts are included in the nine.

Verin was rebuilt in release mode at baseline `1f660359` and at
`a5c3b68` (subsequently landed on main), with the result cache off.
Each new Verin time is a single cold
observation inside the measured operation, excluding parsing, formatting and
answer checking; instructions are reduced by the median counter-read floor.
Mathematica 15.0.0 times and samples are **stored references**, not new
alternating A/B wall samples. Small wall differences across runs are not
speed verdicts. The instruction ratio always divides the candidate Verin
count by the stored Mathematica count.

| Sweep and size | Baseline Verin ms | Candidate Verin ms | Candidate Verin instructions | Stored Mathematica ms | Stored Mathematica instructions | Instruction ratio |
|---|---:|---:|---:|---:|---:|---:|
| Sparse expansion 14 | 29,182.668 | 24,503.505 | 200,286,460,947 | 14,496.413 | 308,970,888,218 | 0.648× |
| Swinnerton–Dyer factorization 6 | 12.550 | 11.696 | 99,508,756 | 9.459 | 135,028,847 | 0.737× |
| Cyclic grevlex Gröbner 6 | >12,000 (diagnostic cap) | 133.685 | 1,629,302,504 | 144.359 | 2,223,704,529 | 0.733× |
| Katsura grevlex Gröbner 9 | 174,670.346 | 84,825.015 | 959,045,504,855 | 125,892.949 | 1,774,620,190,336 | 0.540× |
| Katsura lex Gröbner 5 | 47.291 | 34.824 | 369,929,680 | 101.518 | 1,276,729,063 | 0.290× |
| Integrate log power 80 | 2.256 | 1.838 | 5,901,894 | 471.508 | 5,843,474,987 | 0.001010× |
| Integrate log power 160 | 0.652 | 0.603 | 7,416,856 | 3,985.580 | 49,791,966,699 | 0.0001490× |
| Integrate log power 320 | 1.364 | 1.099 | 14,671,652 | 75,244.783 | 1,011,493,057,443 | 0.00001450× |
| Katsura solve 3 | >12,000 (diagnostic cap) | 5.331 | 20,704,987 | 6.024 | 70,091,848 | 0.295× |

The sparse, lex and logarithm rows reuse the checked December 20 sweep
retry. Factoring uses the checked degree-64 comparison at `a36ca559`.
Cyclic and solve use medians of three stored Mathematica round medians
(three samples each). Grevlex Katsura uses the one stored fully checked
272-element comparison with a raised Mathematica budget. Its original
120 s Mathematica timeout is not used as a measurement; the stored call
finished in 125.893 s. No new Mathematica calls were needed.

## Causes and exact answer checks

- **Sparse expansion:** the original timeout was 270 s. The process did
  exact substitution into a large expanded polynomial after the counter
  stopped; rational coordinates made this unnecessarily expensive. The
  comparison now uses exact integer coordinates without changing the
  expanded inputs or measured operation (`918bbfc6`). A separate direct
  integer calculation from the two input powers matched the returned
  fingerprint. At size six, swapping the historical rational coordinates
  for integer ones cut end-to-end time from 1.017 s to 0.257 s while the
  measured instruction count was unchanged to within 0.01%. The candidate
  still takes more wall time than the stored
  Mathematica sample, despite retiring fewer instructions.
- **Swinnerton–Dyer:** the original timeout was 510 s. The quadratic
  composition check can certify irreducibility before the expensive
  recombination of split modular factors (`a36ca559`). Every coefficient
  matched the exact input, and the stored Mathematica comparison found
  one irreducible factor of degree 64.
- **Cyclic grevlex:** the original timeout was 510 s. Coefficient swell in
  degree-first exact reduction triggered the guarded standard-sugar retry;
  reducing older basis tails and preserving cheap unit-leading divisors
  further cut work. The complete current output matches the earlier
  Mathematica-checked reduced basis byte for byte.
- **Katsura grevlex:** this was the one Mathematica timeout. No Verin
  timeout remedy was needed. Copying sparse runs and reusing coefficient
  storage reduced Verin's work while leaving all 272 printed basis elements
  unchanged relative to the prior checked controls.
- **Katsura lex:** the original Verin timeout was 270 s. Finite-quotient
  order conversion avoids direct lexicographic coefficient growth
  (`882a7a9c`), and primitive augmented rows reduce growth in the wider
  exact elimination (`09bb04a1`). The current basis agrees byte for byte
  with the previously checked result.
- **Logarithm powers:** fixed-precision derivative checks lost digits to
  cancellation. The sweep now checks the exact differentiated identity on
  the positive real domain (`3ea06701`). An independent coefficient check
  recovered exactly `log(x)^n` from each timed Verin answer, at all three
  sizes. A separate 40-digit evaluation lost the cancellation.
- **Katsura solve:** the original timeout was 510 s. Lifting an eliminated
  linear coordinate used to construct a large ambient algebraic quotient
  to rediscover a minimal polynomial. Exact lifted coordinates and a common
  projection root avoid it. The full eight-tuple output is byte-identical
  to the prior answer checked coordinate by coordinate with exact algebraic
  reduction in Mathematica.
