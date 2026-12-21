# Certified modular matrix batches for graded bases

The [packed reducer measurements](2026-12-21-graded-basis-reduction.md)
left cyclic 6 and Katsura 8 above the stored Mathematica wall times at
background priority. The new exact graded reverse lexicographic route
uses F4-style batches. The existing fraction-free Buchberger route
still handles small inputs, other orders, cofactors, and any attempted
lift that cannot be certified within its structural bounds. The public
finite-field operation is unchanged.

## Algorithm and certificate

A batch groups critical pairs at the lowest pending homogeneous degree.
Symbolic preprocessing closes the set of monomial columns under shifts
of the current reducers, then indexes those columns from largest to
smallest. The shifted reducer rows are already triangular; the target
rows cancel those pivots and any earlier new pivot in the batch. Sparse
rows are stored by column index, with one temporary numerical row at a
time. The first prime learns the symbolic layout. Subsequent primes
replay the rows that actually contributed new pivots while their source
supports match. An unexpected support change retries without replay.

Combine matching modular supports by the Chinese remainder theorem and
attempt rational reconstruction. Several reconstructed coefficients can
suggest a common denominator for the rest of a row. Neither support
agreement nor a successful reconstruction alone proves correctness.

The exact check is over the **homogeneous** system. If the original
generators were not homogeneous, homogenization adds a final variable
before computing any modular image. Let `I` be the rational input ideal,
`I_p` the homogeneous image at a witness prime, and `J` the ideal of the
lifted candidate. The verifier:

1. Checks the candidate is reduced, checks that the original inputs
   reduce to zero, and checks the exact S-pairs required by the
   Gebauer–Möller criteria. It uses the same symbolic sparse layout where
   possible, but performs fraction-free integer cancellations for the
   proof. This proves `I ⊆ J` and identifies the initial ideal of `J`.
2. Uses the grade-by-grade rank of the homogeneous input multiples:
   rational rank is at least the rank modulo the witness prime. Thus
   `H(Q/I) ≤ H(F_p/I_p)`. Every witnessed leading monomial of `J` is the
   lead of an element produced by ideal operations in the modular image,
   so `H(F_p/I_p) ≤ H(Q/J)`. Inclusion gives the reverse inequality.
   Equality in every grade proves equality of the two rational ideals.
3. Sets the homogenizing variable to one and interreduces the result.
   With this variable last, the homogeneous reverse lexicographic order
   projects to the requested graded reverse lexicographic order.

A replayed image need not itself prove Buchberger's criterion: the rank
argument only uses its explicitly constructed ideal members. The test
with a rank-losing prime shows why trusting the first image would give a
wrong answer. The cyclic regression also compares the entire result
with an independent finite-field basis of the original generators.

## Profile

The initial prototype spent about 7.2 of its 10.1 normal-priority seconds
in Katsura 8's exact certification. Reusing the symbolic layout alone
helped some; most S-polynomials added no pivot, so replaying only the
productive target rows avoided more numerical work. Katsura 8's late
prime images fell from about 115 ms to about 21 ms in the instrumented
probes. Exact verification moved from one polynomial division per pair
to shared column plans and cut the certificate to about 3.4 s. The
cyclic 6 certificate fell from about 20 ms to about 12 ms. Instrumented
phase clocks are diagnostic; the paired operation measurements below use
unmodified release code.

## Paired release results

Control: `bc47cebf`. Candidate polynomial code: `d8167095`. Each pair
runs the same exact integer Gröbner operation with prebuilt inputs on
one worker, alternating order. Construction, answer serialization, and
comparison are outside the clock; instruction counts subtract the
counter read floor. The two priority settings are reported separately.
The Mathematica 15.0.0 observations are historical, not simultaneous
pairs, and their clocks are not adjusted for the different scheduling.

| Priority and case | Wall seconds, control → matrix | Retired instructions (millions), control → matrix | Stored Mathematica seconds / instructions (millions) |
| --- | ---: | ---: | ---: |
| Background, cyclic 6 | 0.4977 → 0.09868 | 1,581 → 282 | 0.1391 / 2,224 |
| Background, Katsura 8 | 27.48 → 23.70 | 78,994 → 66,785 | 20.76 / 203,623 |
| Normal, cyclic 5 (small control) | 0.001241 → 0.001198 | 14.38 → 14.34 | — |
| Normal, Katsura 4 (small control) | 0.000574 → 0.000583 | 6.132 → 6.135 | — |
| Normal, cyclic 6 | 0.1273 → 0.02417 | 1,586 → 283 | 0.1391 / 2,224 |
| Normal, cyclic 7 (one capped pair) | 150.0 (cap) → 7.471 | 1,802,884 at cap → 79,268 | 120 s cap / no count |

| Normal, Katsura 8 | 6.637 → 6.857 | 78,915 → 66,519 | 20.76 / 203,623 |
| Normal, Katsura 9 | 67.53 → 46.88 | 827,422 → 653,501 | 125.893 / 1,774,620 |


The entries above are medians of three pairs, except for two pairs at
Katsura 9 and one capped pair at cyclic 7.
Every background cyclic 6
candidate run took 96–102 ms, below the stored 139 ms clock, and the
median instruction count fell by 82%. Katsura 8 retired 15–16% fewer
instructions at both priorities, but the background median was still
above the stored wall clock; the normal candidate wall median also did
not improve on the paired control. The two small Buchberger controls
were within 0.3% of control instructions.
Katsura 9 retired 21% fewer instructions than the paired control. Its
Mathematica column uses the completed [limb-reuse comparison](2026-12-20-groebner-coefficient-storage.md);
the general sweep capped Mathematica at 120 s and did not get a result.

Cyclic 7 completed in 7.471 s. The paired Buchberger control reached its
150 s deadline; the instruction count is work done before cancellation,
not a completed-operation measurement. The [stored Mathematica run](2026-12-20-mathematica-wall-gaps.md#unrankable-cases)
also timed out, at 120 s. Neither timeout supplies a finished basis or
justifies reporting an exact speedup ratio. An independent Singular
4.4.1 rational computation matched every exponent and coefficient of
all 209 monic basis polynomials in the candidate result.

## Checks

The other three target cases and both small controls returned identical
entire bases in every paired run. Cyclic 6 and Katsura 8 also matched the
complete packed-reducer outputs, and the Katsura 9 control chain goes
back to the complete Mathematica answer check. No new Mathematica run
was needed.

Scoped Rust verification covered 396 paired regular tests, the new
rank-loss regression, 43 slow polynomial tests, eight slow Gröbner
solving tests, 132 algebra tests, and all-target polynomial Clippy.
The post-merge checking suite passed 188 tests. The C checks passed 59
tests and the compiled end-to-end example. All 125 scoped Python tests
passed against the rebuilt extension.
