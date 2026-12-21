# Closing the remaining dense exact matrix gaps

Follow-up to the [suite and corpus comparison](2026-12-20-real-exact-matrix.md)
and [synthetic rational sweeps](2026-12-20-dense-exact-matrix-followup.md).
The inputs and untimed exact checks are unchanged.

## Exact mechanisms

- **Null space and solve.** A nonsingular modular minor proves independence.
  When the answer has small coordinates, one prime and rational reconstruction
  propose a solution. For a wider null-space basis, two word-prime images can
  recover larger numerators and denominators without constructing the full
  Cramer numerators. Accept only after checking the original equations exactly;
  the null-space path also checks echelon order to keep the canonical free-column
  basis. Dot products use signed 128-bit arithmetic only when a bound proves
  that every product and partial sum fits. The existing exact solvers handle
  larger answers or unlucky images.
- **Rank.** Full modular rank or a verified column-dependence certificate
  can decide at once. Otherwise, when the best image rank is `r`, it is enough
  to prove that every minor of size `r+1` vanishes. Bound those minors by the
  product of the `r+1` largest row norms, extending the prime budget if a later
  image raises the rank. Fixed pivot multipliers also remove division from
  the inner row updates.
- **Characteristic polynomial.** Clear each row of the rational pencil
  separately. Compute the monic polynomial by similarity reduction to
  Hessenberg form over word primes not dividing the row scales. Reconstruct
  the coefficients multiplied by the product of the scales: Hadamard bounds
  the pencil on the unit circle, and therefore bounds each coefficient.
  Dividing out the common scale gives the exact polynomial. Small rational
  and symbolic cases retain their earlier paths.

## Paired measurements

The baseline is `0a34ebf6`. Each case has three blocks with baseline,
new Verin, and Mathematica 15.0.0, rotating their order. Each side runs
twice per block after a warm-up. Times and retired instruction counts
below are medians of the six calls per side on Apple M2. Verin instruction
counts subtract the counter floor; setup, output and checks are untimed.
The two Verin versions returned identical exact outputs; Mathematica's
answers passed the corresponding exact checks.

| Case | Baseline ms | New ms | Mathematica ms | Baseline M instr. | New M instr. | Mathematica M instr. |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Corpus null space, 72×72 | 6.204 | 2.220 | 3.434 | 102.105 | 25.212 | 77.142 |
| Corpus LU solve, 100×100 | 13.458 | 0.572 | 4.939 | 313.234 | 8.884 | 63.918 |
| Suite rank, 80×100 | 19.766 | 2.946 | 12.053 | 485.143 | 63.652 | 203.754 |
| Rational symmetric charpoly, 36×36 | 2150.519 | 1.165 | 26.308 | 26032.343 | 28.497 | 471.712 |
| Suite null space, 80×100 | 10.407 | 10.310 | 22.761 | 206.397 | 193.624 | 387.700 |
| Synthetic null space, 96×96 | 13.186 | 10.854 | 20.323 | 255.761 | 220.581 | 358.507 |
| Suite LU solve, 72×72 | 3.471 | 0.267 | 1.722 | 94.119 | 3.863 | 25.958 |
| Synthetic three-RHS solve, 96×96 | 12.071 | 12.471 | 9.840 | 299.112 | 305.569 | 120.662 |
| Corpus rank, 72×72 | 12.160 | 1.570 | 5.248 | 216.094 | 18.127 | 73.044 |
| Synthetic rank, 96×96 | 21.765 | 3.542 | 22.159 | 484.881 | 67.174 | 352.353 |
| Corpus charpoly, 36×36 | 28.350 | 1.042 | 30.674 | 421.644 | 12.916 | 424.284 |
| Suite charpoly, 30×30 | 12.560 | 0.762 | 17.551 | 174.849 | 6.805 | 222.044 |
| Rational symmetric charpoly, 28×28 | 600.989 | 0.651 | 7.113 | 8315.254 | 13.757 | 187.392 |
| Rational symmetric spectrum, 24×24 | 251.363 | 0.700 | 23.836 | 3283.377 | 11.350 | 508.128 |
| Suite algebraic spectrum, 28×28 | 9.373 | 2.372 | 40.437 | 153.002 | 35.457 | 556.338 |

All four targeted cases are ahead of Mathematica by median time and
retired instructions, also in a separate four-case confirmation run.
Wall time varied across blocks, especially during the latter run; the
instruction reductions persisted. The synthetic three-right-hand-side
solve at 96×96 still trails Mathematica: the short lift is not sufficient
for its larger exact coordinates and adds about 2% instructions before
falling back to the previous solver.
