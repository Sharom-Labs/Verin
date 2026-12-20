# Everyday symbolic work

The release benchmark screen ranked by retired instructions inside the measured
operation, not by time spent parsing fixtures or printing results for the output
check. A three-repeat screen covered 191 existing workload IDs spanning core
arithmetic, expansion, differentiation, substitution, common-subexpression
elimination, printing, solving, and polynomial and series controls. Matrix
algebra (including LU and linear-system solve), the Mathematica sweeps, and the
30,000-digit numerical cases were out of scope. Gröbner bases, limits, and
factorization were screened as controls, not optimized here.

The heaviest everyday cases were the gait Jacobian (30.8 million instructions),
the manual pendulum Jacobian (5.9 million), the widest text and LaTeX polynomial
printers (4.1 and 3.9 million), and pendulum common-subexpression elimination
(2.9 million). The gait profile spends far more of the measured region in
canonical construction of the derivative terms than in dependency analysis;
the much larger setup and output-check stacks in a whole-process profile do not
count towards its instruction total. The additions to a 5,000-term settled sum
were the largest core arithmetic case (approximately 1 million instructions).

Parsing and assumptions were poorly represented in the existing workloads:
fixtures generally parse in setup, and `Time_assumption.time_ncpow` compares
already-built powers rather than querying assumptions. Four native workloads
measure parsing an ordinary rational expression, deciding a predicate under a
real affine assumption, expanding a degree-12 binomial, and solving a quadratic.
The Lighthouse Jacobian fixture now constructs the variables explicitly: the
parser resolves bare `gamma` to the registered function instead of a variable.

## Changes

- Propagate derivative-dependency masks up the walk without revisiting each
  node and looking up its children again. This works for both symbols and
  independent calls such as `q(t)`.
- Share the initial common-subexpression plan and reuse the candidate buffers.
  Substitution no longer checks two maps at each visited node; binders still
  start with only the replacements visible in their scope.
- Recognize already-expanded canonical sums of small integer monomials without
  converting them to polynomials. Other cases take the existing path, including
  coefficients that construction may have been unable to collect within its
  arithmetic budget.
- Keep short operand lists in the parser inline. Let ordinary arithmetic in
  both printers bypass unrelated presentation handlers and reuse the view of a
  power's exponent.
- Test points lazily in a one-variable assumptions query, without accepting a
  witness until domain membership, definedness, and the retained guards have
  been checked. Return exact rational roots for elementary linear and small
  quadratic cases without invoking factorization and isolation; recording keeps
  the existing certificate path.

## Paired results

`eac8cca7` was compared with `1cbd72d7` in alternating order, with one thread,
five process pairs and three measured repetitions per process. Both builds
used the same harness and passed all 63 output checks. The harness called 21
workloads faster and 42 within noise, with none slower. The geometric mean
of the candidate/baseline instruction ratios was 0.896. The earlier broad A/A
screen had a median absolute log ratio of 0.0042; the paired verdict also
accounts for the spread of each workload's process medians.

| Workload | Baseline instructions | Candidate instructions | Change |
| --- | ---: | ---: | ---: |
| Quadratic solve | 344,727 | 45,473 | −86.8% |
| Already-expanded sum | 98,821 | 11,660 | −88.2% |
| Wide polynomial, LaTeX | 3,906,815 | 2,972,091 | −23.9% |
| Wide polynomial, text | 4,103,809 | 3,248,113 | −20.9% |
| Pendulum manual Jacobian | 5,898,462 | 5,126,005 | −13.1% |
| Affine assumption | 247,868 | 216,992 | −12.5% |
| Parse rational expression | 115,904 | 105,709 | −8.8% |
| Pendulum substitution | 861,718 | 797,954 | −7.4% |
| Pendulum common-subexpression elimination | 2,797,641 | 2,618,297 | −6.4% |
| Gait Jacobian | 31,182,223 | 30,951,599 | within noise |
| Add to 5,000 terms | 937,332 | 937,336 | within noise |
| Expand degree-12 binomial | 154,871 | 154,930 | within noise |

To repeat the highlighted comparisons, set `VERIN_SYMPY_BENCHMARKS` to a
local copy of the benchmark inputs and run:

```sh
just bench --compare 1cbd72d7 --rounds 5 --repeats 3 --threads 1 --baselines never \
  --only verin:everyday: --only TimeExpand --only TimePolyPrintin \
  --only TimeLargeExpressionOperations --only Gait2DDerivatives \
  --only Time_Arit.time_Add_thousands
```
