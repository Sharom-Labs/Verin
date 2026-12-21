# Multivariate factorization and GCD scaling

Dense factors in six variables took **142 → 80 ms**. At the same size,
the integer GCD went from **1.79 s to 19.7 ms** and the Gaussian-integer
GCD from **12.4 s to 80 ms**. These are paired Verin comparisons on new
inputs, not comparisons against Mathematica. The earlier three-variable
families already beat the available Mathematica observations; they stay
close to their previous cost.

## Algorithms and exact checks

- **Wang/Hensel products.** For sufficiently dense modular products,
  split packed exponents between fields. Each pair of prefixes selects a
  disjoint output band; suffix sums index a bounded coefficient buffer.
  Accumulate residues in that band instead of sorting all term products.
  Small and widely scattered products keep the existing path. The
  leading coefficients and lifting acceptance tests are unchanged.
- **Low-degree GCD.** For two monic quadratics in a common variable,
  subtraction gives a remainder of degree at most one in that variable.
  If its linear coefficient divides its constant coefficient, the
  resulting monic linear candidate can be checked by Horner division
  using packed products in the other variables. The second cofactor
  follows by subtraction. The inputs are monic, so no nonunit factor
  independent of that variable can be missed. If the remainder is zero,
  has no linear term, or the trial division fails, the existing search
  still decides the GCD. The same reasoning applies over the Gaussian
  integers; scalar contents and units are restored separately. Bounded
  dense trial division remains first for compact integer grids.

All 114 pairs were checked independently with exact polynomial
arithmetic. Factors multiply to the input; in the synthetic panel both
expected primitive linear factors must appear, and in the stored affine
family the degrees and multiplicities must match an independent
univariate factorization. GCDs were multiplied back with both
cofactors, checked against the constructed greatest divisor and checked
for scalar content (up to a Gaussian unit in the Gaussian case). The
synthetic cofactors are distinct monic linear polynomials in a single
variable, so they are coprime. The reference Gaussian cofactors have
unit leading terms in a variable absent from their nonzero difference.
The final timed results reproduced independently audited full outputs.

## Near-one-second comparison

Mathematica 15.0.0, using the near-one-second ladder in
[`mathematica_sweeps.py`](../../just/mathematica_sweeps.py). Existing
points were not retimed. The factor sweep obtained three missing sizes;
29 was in the target band of 0.75–1.5 s. GCD probes at 38, 31 and 28
hit the per-probe limit; the kernel was suspended on the next startup.
No Wolfram calls were made after that. The fallback GCD anchor is the
largest completed stored size, 25 (0.202 s), not a one-second point.
The Wolfram pass charged 67.96 of its 3,600 seconds, including startup
and checking. Timed-out and suspended probes are not fit data.

Verin release comparison: `2cfad1bb` → `3be55dea`, result cache off,
parsing/input expansion and checks outside the timed region. Wall times
and retired instructions come from the operation only; instruction
counts subtract the counter floor. Longer alternating control repeats
replace the three-sample Verin medians where available. Mathematica
wall times use the stored sample policy; the new near-second rows are
single probes. The two sides were not timed simultaneously.

| Operation | Size | Seconds: before → after / Mathematica | Million instructions: before → after / Mathematica |
|---|---:|---:|---:|
| Factor | 21 | 0.01003 → 0.00927 / 0.37731 | 114.32 → 114.34 / 974.66 |
| Factor | 25 | 0.01917 → 0.01779 / 0.30641 | 235.34 → 234.53 / 1,936.93 |
| Factor | **29** | 0.03334 → 0.03214 / **1.26983** | 425.99 → 424.12 / 3,240.37 |
| GCD | 16 | 0.00655 → 0.00661 / 0.04434 | 87.70 → 87.89 / 714.70 |
| GCD | 20 | 0.01776 → 0.01766 / 0.10999 | 223.90 → 223.93 / 1,553.36 |
| GCD | **25** | 0.04623 → 0.04699 / **0.20242** | 631.42 → 631.42 / 3,127.69 |

Local log–log slopes over these rows (before → after / Mathematica):

| Operation | Elapsed | Instructions |
|---|---:|---:|
| Factor | 3.72 → 3.85 / 3.62 | 4.08 → 4.06 / 3.73 |
| GCD | 4.38 → 4.39 / 3.40 | 4.42 → 4.42 / 3.31 |

The anchor elapsed ratios are 0.025× and 0.232× respectively; the
instruction ratios are 0.131× and 0.202×. Both instruction fits are
steeper than the reference, so these wins do not establish a better
asymptotic rate. The factor reference is nonmonotone at 21 and 25, so
its three-point elapsed fit in particular should not be extrapolated.
The three saved six-variable Gaussian GCD controls at degrees 1–3 were
also checked against the same inputs: candidate ratios were 0.14–0.17×
in elapsed time and 0.18–0.20× in instructions. They are small fixed
controls, not near-second anchors.

## Dense and sparse panel, 2–6 variables

There were no matching stored timings for these additional families, so
these are Verin-only after the suspension. In each case there is a main
variable `x` and a list of the remaining variables `y0, …, y(k−2)`.
Sizes `n = 2, 4, 7` change the coefficients' degrees, not the degree in
`x`. Define `P = sum(y_i)` and `Q = sum((i+2)*y_i)`. For the dense
family use `a = (1+P)^n + 2*(1+Q)^(n−1)` and `b = (2+Q)^n + P`.
For the sparse family use `a = 5 + sum((i+1)*y_i^(2n+i) + y_i^n)`
and `b = −2 + sum((i+3)*y_i^(3n+i) − y_i^(n+1))`. Expand the
inputs before timing:

- Factor `(x+a)*((1+y0)*x+b)` over the rationals.
- GCD of `g*(x+b)` and `g*c`, where `g = x+a` over the rationals or
  `g = x+a+i*b` over the Gaussian integers. Use `c = x+a+1` in the
  sparse family; in the dense family use `c = x+b+2` over the rationals
  or `c = x+b+2+i` over the Gaussian integers.

`factor` does not expose Gaussian or other algebraic coefficient
extensions; `gcd` has a Gaussian path but no general extension option.
For example `(x²−2)` stays irreducible under `factor`, and the GCD of
`(x²−2)(y+1)` and `(x−√2)(y+1)` outside an extension is `y+1` rather
than `(x−√2)(y+1)`. No radical-as-an-indeterminate case is reported as an
extension-field measurement.

Largest-size comparisons in six variables:

| Family | Seconds: before → after | Million instructions: before → after |
|---|---:|---:|
| Dense factor | 0.142 → 0.0800 | 2,051 → 1,253 |
| Dense GCD | 1.792 → 0.0197 | 22,808 → 167 |
| Dense Gaussian GCD | 12.403 → 0.0800 | 131,101 → 827 |
| Sparse factor | 0.0267 → 0.0164 | 254 → 257 |
| Sparse GCD | 0.0141 → 0.0146 | 117 → 117 |
| Sparse Gaussian GCD | 0.0540 → 0.000528 | 638 → 6.72 |

The dense Gaussian control exceeded the ordinary harness cap and was
repeated separately with a 20-second cap, one measured operation per
fresh process, three alternating pairs. All six results were complete
and exactly matched the audited answer. The wall-only sparse factor
improvement does not correspond to fewer instructions.

Three-point local slopes below are **elapsed / instructions**, from
before to after. They describe these rungs, not asymptotic complexity.

| Variables | Dense factor | Dense GCD | Dense Gaussian GCD |
|---:|---:|---:|---:|
| 2 | 0.96 / 0.97 → 0.90 / 0.98 | 0.94 / 0.95 → 0.79 / 0.97 | 0.80 / 0.89 → 0.79 / 0.92 |
| 3 | 1.40 / 1.42 → 1.11 / 1.41 | 2.08 / 2.03 → 1.83 / 2.02 | 1.41 / 2.09 → 0.45 / 0.45 |
| 4 | 2.33 / 2.30 → 2.23 / 2.19 | 3.37 / 3.62 → 1.39 / 1.49 | 4.00 / 3.59 → 0.81 / 0.96 |
| 5 | 3.38 / 3.26 → 3.14 / 3.03 | 5.15 / 5.27 → 3.07 / 2.49 | 4.78 / 4.70 → 3.46 / 3.16 |
| 6 | 3.98 / 4.04 → 3.54 / 3.66 | 6.11 / 6.11 → 3.84 / 3.76 | 6.00 / 5.98 → 3.80 / 3.64 |

| Variables | Sparse factor | Sparse GCD | Sparse Gaussian GCD |
|---:|---:|---:|---:|
| 2 | 0.92 / 0.92 → 0.89 / 0.91 | 0.20 / 0.18 → 0.21 / 0.22 | 0.15 / 0.17 → 0.16 / 0.17 |
| 3 | 2.61 / 2.72 → 2.29 / 2.49 | 0.87 / 0.90 → 0.89 / 0.90 | 1.03 / 0.94 → 1.04 / 0.95 |
| 4 | 0.94 / 1.10 → 1.02 / 1.11 | 2.29 / 2.11 → 2.13 / 2.10 | 1.85 / 1.68 → 1.92 / 1.69 |
| 5 | 1.18 / 1.46 → 1.39 / 1.47 | 1.46 / 1.38 → 1.03 / 1.37 | 1.59 / 1.45 → −0.03 / 0.05 |
| 6 | 1.91 / 1.58 → 1.52 / 1.58 | 1.56 / 1.25 → 1.61 / 1.26 | 1.36 / 1.29 → 0.05 / 0.03 |

Small-input controls used seven alternating process pairs with eleven
repeats each. The largest upward change in retired instructions across
size-two inputs was 1.74%; the three largest increases in that metric
were within 1% in elapsed time. Regular tests passed with regressions
fatal. Trying the new block division before the old dense shortcut had
added 12.7% instructions on the four-variable dense GCD at size four;
keeping the dense shortcut first returned it to its prior cost (0.998×).
An alternative that preferred the quadratic main variable in Wang
lifting was slower on the mixed nonmonic inputs and was not kept.
