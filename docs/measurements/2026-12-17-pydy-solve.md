# PyDy linear solves (2026-12-17)

SymPy's `TimeMatrixSolvePyDy*` workloads solve the equations of motion
`M·x = F` of PyDy's n-link pendulum on a cart (`crates/benchmarks/src/programs/pydy.rs`).
Their entries are polynomials in masses, lengths, and `g` with the
undefined functions `q(t)`, `u(t)`, `F(t)` and `sin(q(t))`, `cos(q(t))`.
Cedar was 3 to 238 times slower than symrs on the `LUsolve`, `cholesky_solve`,
and `LDLsolve` variants.

## Cause

- The entry domain (`crates/linear-algebra/src/domain/`) read only numbers,
  symbols, `ⅈ`, sums, products, and natural powers, so any call sent the
  matrix to the expression path: Berkowitz and Cayley-Hamilton on
  expressions, then `cancel` (mostly multivariate gcd) on every solution
  entry, ~90% of the samples.
- In the domain, `lowest_terms` tested the whole denominator for
  irreducibility to skip the gcd. PyDy's determinants are a monomial times an
  irreducible polynomial (`l0²·l1²·m2·(…)` for two links), which never passes,
  so every entry ran the full gcd (62% of the 2-link solve once in the domain).
- The 3-link system's key space (18 variables) exceeded the domain's `2^48`
  limit, so it stayed on the expression path.

## Changes

- Calls and applications (`sin(q(t))`, `q(t)`, `f′(t)`) are read as opaque
  generators, independent indeterminates (`domain/read.rs`). Results are
  identities over independent generators, so they hold after substituting
  the generators' values. Roots and negative powers stay on the expression
  path. If the determinant written back constructs to 0 (construction knows a
  relation between generators), solves, inverses, and square reductions take
  the expression path.
- Lowest terms without a gcd (`domain/denominator.rs`): `D = c·x^μ·R` with
  `R` primitive and free of monomial factors; variables are primes not
  dividing `R`, so `gcd(N, D) = x^min(μ, ν)·gcd(N, R)`, and for an
  irreducible `R` that is `R` exactly when `R` divides `N`. Computed once per
  denominator; the result is the full gcd's (domains with `ⅈ`, where `cancel`
  treats `ⅈ` as a generator, keep the old path).
- `divide_if_exact`: a division that may not be exact keeps every quotient
  term within `deg dividend − deg divisor` per variable, so packed exponents
  never carry into the next variable. Key spaces up to `2^62` are allowed (a
  sum of two keys, the most any operation forms, stays below `2^63`).
- The sparse accumulator hashes keys with one multiply instead of SipHash.
- A constant quotient is tested by its monomials before dividing.

Every stored workload result is unchanged.

## A/B

`just bench --compare 61be85d` (main after merging, 5 processes per build ×
9 runs, instructions of the measured region): 25 workloads faster, 2 flagged
slower (`TimePow16.time_A[0]` +2.2%, `TimePolyManyGens.time_create_poly[1]`
+5.0%), both "same" on two reruns; the rest the same. Geometric mean B/A
0.955.

| Workload | Main | After | After / main | symrs | Against symrs | SymPy |
|---|---:|---:|---:|---:|---|---:|
| `TimeMatrixSolvePyDyFast.time_LUsolve[0]` | 2,930,474 | 279,138 | 0.095 | 785,097 | 2.8× faster | 16,542,885 |
| `TimeMatrixSolvePyDyFast.time_LUsolve[1]` | 39,375,920 | 3,686,846 | 0.094 | 2,179,363 | 1.7× slower | 56,627,174 |
| `TimeMatrixSolvePyDyFast.time_LUsolve[2]` | 1,256,364,168 | 153,237,810 | 0.122 | 5,285,217 | 29× slower | 152,776,097 |
| `TimeMatrixSolvePyDySlow.time_cholesky_solve[0]` | 2,898,651 | 279,152 | 0.096 | 936,344 | 3.4× faster | 13,871,046 |
| `TimeMatrixSolvePyDySlow.time_LDLsolve[0]` | 2,896,584 | 278,974 | 0.096 | 902,211 | 3.2× faster | 13,815,106 |
| `TimeMatrixSolvePyDySlow.time_linsolve[0]` | 2,896,381 | 278,949 | 0.096 | 39,734,967 | 142× faster | 504,000,740 |
| `TimeMatrixSolvePyDySlow.time_solve[0]` | 2,896,794 | 278,993 | 0.096 | 41,158,929 | 148× faster | 524,967,048 |

Other solves also gained (`TimeMatrixSolve*` 8%, RREF, rank, null space, and
`TimeInv*` B 2–4%: the hasher and the monomial test before dividing).

## Where the 2- and 3-link solves go

Profiles (`samply`, release with line tables):

- 2 links (3 × 3, 9 variables): writing the expanded results and the
  determinant guard ~41%, fraction-free elimination ~30% (sparse
  accumulator), reading the entries ~9%, the irreducibility test ~5%.
- 3 links (4 × 4, 18 variables, 2,600 output terms): elimination ~70%,
  writing ~14%, the irreducibility test ~9%.

Writing the 3-link result alone costs about 4 times symrs's whole solve, and
the elimination of expanded polynomials about 20 times. symrs, like SymPy's
`LUsolve`, returns nested unexpanded expressions. So these two workloads
cannot pass symrs while solutions are written expanded in lowest terms; the
form is an open question (`docs/design/open-questions.md`, "Linear solves
with function entries"). Tried and dropped: ranking each written factor once
so terms arrive sorted (1%), testing only the lead monomial's variables in
exact division (under 1%).

## Tests

- `tests/linear-algebra/generators.rs`: a solution satisfies its system at
  an exact point (regular tier); seeded systems up to 4 × 4 checked at exact
  points, each generator replaced by its own rational, and quotients over
  denominators with monomial factors (also a generator, `m·sin(x)`) equal to
  `cancel` of Cramer's rule (slow tier).
- `echelon_form` of a matrix with `sin`, `cos` now takes the domain's
  fraction-free form; a root matrix keeps the expression path (and its
  determinant `√t·√t - 1 = t - 1` shows why roots stay there).
- `just test` on linear algebra, algebra, checking, `cedar`, benchmarks;
  `just test-slow` on linear algebra; `just test-python`; clippy
  `-D warnings`; `cargo fmt --check`; `cedar-generate --check`.
