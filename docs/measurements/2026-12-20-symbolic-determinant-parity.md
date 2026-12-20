# Expanded symbolic determinant parity

The `determinant_symbolic` sweep computes the expanded determinant of a
matrix of independent symbols. Sizes 8 and 9 are the large cases in this
sweep; 3–7 are included as regression controls. The comparison uses paired,
alternating Verin runs against main (`a674f10e`), with fresh workspaces,
cache disabled, inputs prepared before measurement, and printing outside
the measured region. Each process warms up once; sizes 3–6 use 36 samples
per revision, and sizes 7–9 use 16.

The Mathematica columns use recorded Mathematica 15.0.0 sweep medians,
with its expression cache cleared before each timed `Det`. Input preparation
and exact validation are excluded. Instructions are retired instruction counts,
not estimates from elapsed time.

| n | Main ms | Verin ms | Mathematica ms | Verin / Mathematica instructions | Verin / main instructions |
|---:|---:|---:|---:|---:|---:|
| 3 | 0.046 | 0.047 | 0.072 | 0.587× | 1.012× |
| 4 | 0.032 | 0.030 | 0.175 | 0.180× | 0.990× |
| 5 | 0.186 | 0.187 | 1.060 | 0.146× | 1.004× |
| 6 | 2.901 | 2.961 | 3.470 | 0.543× | 1.001× |
| 7 | 4.398 | 0.476 | 9.553 | 0.046× | 0.105× |
| 8 | 43.639 | 3.881 | 23.598 | 0.123× | 0.082× |
| 9 | 689.548 | 52.926 | 62.584 | 0.357× | 0.071× |

Main trailed Mathematica at sizes 8 and 9; the candidate is ahead at both
by time and by instructions. Below size 7, the control runs stayed within the noise of the main comparison.
The initial paired run without warm-up also reached both targets: 4.155 ms
at size 8 and 62.225 ms at size 9.

## Why the generic case was slow

A matrix of independent symbols has `n!` distinct terms in its expanded
determinant (40,320 at size 8 and 362,880 at size 9). A sampling profile of
the previous canonical construction spent most of this time creating, sorting,
inferring facts for, and interning products, not doing coefficient arithmetic.
Multivariate interpolation cannot avoid producing these terms and would add
work to recover support and signs that are already known.

The exact path streams matchings when each nonzero entry has a private
factor, which proves that the resulting monomials are distinct. For the
homogeneous square-free unit-coefficient case it sorts compact support masks
before building expressions. It then reuses the unchanged prefix of adjoining
products, their proven scalar facts, and a single interning lookup. The output
is still the ordinary canonical expanded polynomial. For other coefficients,
repeated powers, nontrivial domains, or expressions without the required
support proof, the ordinary exact construction still applies.

## Answer checks

At each size, the exact expanded polynomial from main, the candidate, and
Mathematica was checked coefficient by coefficient, outside timing. Each
monomial must choose exactly one entry from each row and column, with its
permutation sign; no permutation may appear twice, and the count must be
`n!`. Together these conditions verify every coefficient without relying on
numerical substitutions or on an expression hash.

All 64 matrix regression workloads matched main and stayed within
measurement noise. Five additional symbolic matrix shapes (sparse with
signed entries, a common row factor, a rational coefficient, repeated
variables, and a squared entry) also matched main exactly, without a
measured slowdown.

Formatting and scoped Clippy checks passed, along with 161 regular Rust
checks, 31 slow Rust checks, and 87 Python linear-algebra tests. The existing
slow pivot test allocation flag was unchanged from main (444,208 bytes).
