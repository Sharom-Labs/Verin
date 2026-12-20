# Exact dense powers and Hermite reduction against Mathematica 15

The benchmarks use the `expand_dense` and `integrate_hermite` inputs from
[`just bench-mathematica`](../design/mathematica-comparison.md). Times are
medians in milliseconds. Ratios divide Verin's retired instructions by
Mathematica's in the corresponding checked sweep; they are not wall-time
ratios. A dash means no checked starting sample. The sweep medians below
come from different runs, not a single alternating A/B. The original
measurements used `f6441898`; the changed dense-power sweep used `0e36812f`.

## Hermite reduction

Cross-multiplying each partial rational term made the intermediate
denominator of a multiplicity-`m` square-free factor a power of degree
quadratic in `m`. A profile of the original size-24 case (1.49 trillion
instructions) put almost all samples inside the resulting polynomial GCD.
Building the numerator by Horner's rule keeps the pole order linear; the
Bézout inverse is reused across the recurrence. The intermediate version
still normalized with a dense global rational GCD. The final source
(`299cae27`) instead cancels against the known square-free factors locally.
Combining lowest-terms fractions with coprime denominators preserves
lowest terms, so no final global GCD is needed. A faster polynomial backend
can accelerate individual primitives, but cannot fix the growth of the
original intermediate representation.

| n | Original ms (Verin / Mathematica) | Intermediate ms (Verin / Mathematica) | Final ms (Verin / Mathematica) | Original ratio | Intermediate ratio | Final ratio |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 0.100 / 5.199 | 0.080 / 4.873 | 0.086 / 5.550 | 0.0177× | 0.0173× | 0.0170× |
| 4 | 0.241 / 13.170 | 0.192 / 12.476 | 0.149 / 11.931 | 0.0173× | 0.0133× | 0.0106× |
| 8 | 15.144 / 18.278 | 3.335 / 16.854 | 0.361 / 17.482 | 0.8657× | 0.2120× | 0.0188× |
| 12 | 342.578 / 29.959 | 35.034 / 26.367 | 1.323 / 28.602 | 10.3065× | 1.2581× | 0.0460× |
| 16 | 3,568.923 / 70.003 | 274.920 / 71.886 | 4.048 / 75.490 | 44.9443× | 3.4872× | 0.0603× |
| 24 | 151,793.846 / 206.014 | 6,312.583 / 170.542 | 32.645 / 166.197 | 676.2173× | 29.1380× | 0.1738× |
| 32 | — | 67,899.576 / 421.577 | 223.134 / 264.278 | — | 168.6145× | 0.6053× |

Both systems' results were checked by differentiation. Exact tests cover
a repeated pole and rational functions with mixed pole orders.

## Dense power expansion

The previous binary powering spent nearly all of the sampled size-80
profile (114.9 billion instructions) multiplying term pairs. For a
fixed affine rank `r` with a full output simplex, squaring can consider
`O(n^(2r))` pairs for `O(n^r)` resulting monomials. If the support is
affinely independent, distinct choices of multiplicities give distinct
monomials. Full modular rank certifies independence over the rationals;
then a binomial recurrence emits each exact coefficient once, followed
by ordinary canonical ordering. The optimization does not assume unit
coefficients, an origin monomial, or single-variable monomials. If the
rank proof fails, use ordinary polynomial multiplication. Opt-in FLINT
is a fit for dense products with collisions and a compact exponent box;
the independent-support case does not need it.

| n | Original Verin ms | Changed Verin ms | Mathematica ms (changed sweep) | Original ratio | Changed ratio |
|---:|---:|---:|---:|---:|---:|
| 10 | 0.360 | 0.322 | 0.299 | 0.7432× | 0.6285× |
| 20 | 3.006 | 1.167 | 1.843 | 1.0302× | 0.5829× |
| 30 | 17.053 | 3.774 | 5.332 | 2.4675× | 0.6184× |
| 40 | 50.416 | 13.119 | 12.143 | 3.3448× | 0.6285× |
| 60 | 1,059.657 | 36.443 | 38.694 | 21.5707× | 0.7210× |
| 80 | 7,215.351 | 100.060 | 97.450 | 73.3951× | 0.7524× |
| 100 | 208,403.092 | 211.347 | 195.466 | 348.0249× | 0.7642× |
| 120 | — | 411.552 | 394.264 | — | 0.7342× |
| 160 | — | 932.766 | 1,117.418 | — | 0.7219× |
| 200 | — | 2,055.091 | 1,916.040 | — | 0.7609× |

The original and changed runs used the same timed expressions and checked
exact specialization outside the timed section. The two largest sizes
used two pairs each at an integer specialization. Separate alternating
Verin runs checked full answers for small sizes and exact specialization
at larger sizes. The later integrated build `7a878f9e` used 0.297–0.462×
Mathematica instructions across this sweep against these same stored
Mathematica medians; its 609 paired workload outcomes agreed with main
and its one timing flag did not reproduce. An exact property check also
compares the power with repeated schoolbook multiplication, including
signed nonunit coefficients and supports with exponent collisions.
