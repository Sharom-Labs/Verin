# Exact determinant speed against Mathematica 15

Both determinant sweeps reach instruction and wall-time parity with Mathematica
15.0.0 at every measured size.

## What changed

The dense univariate determinant was doing fraction-free elimination over
integer polynomials. Its intermediate minors grow in both degree and
coefficient size, so most of the work was arithmetic on those minors, not
constructing the answer. For a dense affine pencil `A + x B`, Verin now clears
row denominators and works over machine-word prime fields. If `B` is invertible
in an image, a matrix solve and a Hessenberg characteristic polynomial give
all coefficients in cubic time, instead of performing a full elimination at
`n + 1` evaluation points. A singular leading image uses evaluation and
interpolation, not an assumption that the determinant vanishes. The integer
coefficient bound fixes the CRT stopping point; the result retains the original
row scaling and sign.

For rational determinants, substantial row denominator clearing makes Bareiss
more expensive even at moderate sizes; the modular path now starts earlier
there. For large dense integer images with small entries, Verin recovers one
entry of the inverse by prime-power lifting. The entry's reduced denominator
is a certified divisor of the determinant by Cramer's rule. A smaller bound
for the quotient means fewer independent modular factorisations. If the
lifting image is singular or the fast path does not apply, the original
bounded CRT remains available. Neither route changes the worker budget.

## Paired sweeps

Release builds of `af8f3d93` and `f60ab11f` (`main`) used the inputs, measured
region, counter-floor subtraction and cache settings of
[`just bench-mathematica`](../design/mathematica-comparison.md). Mathematica
columns come from the stored checked sweep medians for 2026-12-19. Paired results agreed on
the exact rationals and on the full printed polynomials. A separate Wolfram
Engine run checked each result against Mathematica, comparing every coefficient
for the polynomial determinants.

The rational points use three alternating A/B rounds of three measured calls;
polynomial sizes through 40 use two rounds of two calls. Each process has one
warm-up. For polynomial sizes 60, 80 and 120 the old implementation was too
costly for repeated calls, so each has one additional cold A/B pair with full
answer comparison; the table uses that baseline instruction count and the
candidate median from warm processes. Both ratio columns are retired
instructions; smaller is better.

| Sweep | Size | Verin ms | Mathematica ms | Verin / main instructions | Verin / Mathematica instructions |
|---|---:|---:|---:|---:|---:|
| `determinant_polynomial` | 5 | 0.034 | 0.105 | 0.9960 | 0.306 |
| `determinant_polynomial` | 10 | 0.094 | 0.412 | 0.2499 | 0.201 |
| `determinant_polynomial` | 20 | 0.282 | 2.293 | 0.0314 | 0.154 |
| `determinant_polynomial` | 40 | 1.346 | 12.710 | 0.0014 | 0.176 |
| `determinant_polynomial` | 60 | 4.562 | 69.727 | 0.0006 | 0.126 |
| `determinant_polynomial` | 80 | 11.426 | 199.237 | 0.0003 | 0.119 |
| `determinant_polynomial` | 120 | 48.468 | 721.554 | 0.0002 | 0.129 |
| `determinant_rational` | 10 | 0.037 | 0.249 | 0.9908 | 0.339 |
| `determinant_rational` | 20 | 0.162 | 0.607 | 0.1875 | 0.165 |
| `determinant_rational` | 40 | 0.697 | 1.250 | 0.2602 | 0.500 |
| `determinant_rational` | 80 | 3.379 | 6.013 | 0.1048 | 0.462 |
| `determinant_rational` | 120 | 12.609 | 16.188 | 0.0822 | 0.582 |
| `determinant_rational` | 160 | 10.885 | 33.214 | 0.0172 | 0.163 |
| `determinant_rational` | 240 | 31.198 | 102.019 | 0.0103 | 0.143 |

## Rational determinant diagnosis

At size 20, a single-thread allocation probe around the exact determinant
(after building the same input) measures 9,228 allocations and 306,688 bytes
before the crossover change, versus 71 allocations and 34,200 bytes after it.
The modular route needs six primes; it avoids the repeated large-integer
operations of the fraction-free path.

At size 240, merely tiling the panel update did not close the wall-time gap.
In the cycle-counter probe that experiment retired about 3.07 billion
instructions in 996 million cycles (3.1 IPC), versus 519 million instructions
in 121 million cycles (4.3 IPC) with divisor lifting. The single-thread
allocation probe confirms that the new route uses 8 modular determinant
images rather than 166. It allocates more often (19,462 calls versus 1,604,
mostly small integer temporaries), but cumulative allocated bytes fall from
42.94 MB to 15.47 MB. Far fewer images also means far fewer full matrix panel
updates; the byte counts measure allocation, not hardware cache traffic.

## Regression checks

The scoped gate test runner passed all 77 regular and 28 slow
linear-algebra tests. All 87 Python linear-algebra tests passed. Formatting
and Clippy for the affected crate passed. The dense slow tests include
row-swapped determinants, singular leading images in the polynomial route,
and a nonzero integer determinant with a singular lifting image.

The paired corpus covered 64 determinant, inverse and solve programs. All
answers matched, three workloads improved, and 60 were within the harness
noise threshold. The remaining workload, the 6 × 6 determinant of matrix B,
initially flagged a 2.2% instruction increase. A targeted ten-round A/B with
20 calls per process did not reproduce it (0.999× main instructions), so
there was no confirmed regression.
