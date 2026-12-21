# Short-denominator series division

The [near-second comparison](2026-12-20-near-second-scaling.md)
identified `log(1+x)/(1-x-x^2)` as a likely future crossover. The direct
expression was building a dense reciprocal and then performing a dense
rational Cauchy product. For a short integer divisor with a unit
constant, clearing the numerator's denominators once allows an integer
recurrence: each coefficient depends on only the short divisor prefix.
The numerator and divisor remainders bound the result; other inputs
keep the general path.

Alternating A/B/B/A release runs against `b98fe7f1` matched the full
exact series at all five orders. Operation times and instructions are
medians of two fresh processes per revision. Separate fresh pairs
against Mathematica 15.0.0 checked all terms, not point values.

| Order | Before (s) | Recurrence (s) | Before / after instructions (M) | Recurrence / Mathematica, fresh pair (s) |
| ---: | ---: | ---: | ---: | ---: |
| 640 | 0.165 | 0.030 | 539 / 99 | 0.021 / 0.387 |
| 960 | 0.456 | 0.070 | 1774 / 221 | 0.065 / 1.016 |
| 1280 | 1.073 | 0.124 | 4058 / 402 | 0.113 / 1.733 |
| 1600 | 2.359 | 0.220 | 8735 / 661 | 0.228 / 2.839 |
| 1920 | 3.795 | 0.310 | 13906 / 1000 | 0.288 / 3.673 |

Log-log least-squares fits over the five measured sizes: A/B elapsed
**2.90 → 2.13**, instructions **2.99 → 2.10**. The fresh Verin /
Mathematica fits were **2.41 / 2.06** elapsed and **2.11 / 2.28**
instructions. The wall fit is noisier and still steeper for Verin in
that run, but the old projected crossover was not observed: at order
1920 (twice the previous anchor), Verin remained about 13× faster in
the fresh paired operation clock. These are range fits, not asymptotic
claims.
