# Exact dense complex inverse against Mathematica 15

For a matrix over the Gaussian rationals, clear the row denominators and
perform fraction-free Gauss–Jordan directly on Gaussian integers. The final
pivot is shared by all the exact quotients. The reader recognizes Cartesian
rational entries without first building separate term maps. Small sparse
matrices still use their shared cofactors; symbolic inverses keep their
original determinant and domain guards.

## Comparing the alternatives

Three alternatives were replayed against `47bcdbb4`. On the four exact
`TimeInvGE` workloads, all outputs agreed byte for byte with the baseline.
The additional symbolic denominator-factor cache made D take 14.5% more
instructions and 18.8% more time. Unconditionally routing the numeric
inverse through scalar elimination made C take 14.4% more instructions;
adding the Cartesian reader and faster row updates reduced this increase to
13.7%. The prior small sparse cofactor path explains why neither numeric
variant was an improvement on C as written. The final implementation keeps
that path and does not include the symbolic denominator cache. Its four
controls were within 0.6% of the baseline by retired instructions.

## Dense numeric cases

Each size uses an exact diagonally dominant matrix with diagonal real part
`12n/7`, off-diagonal real parts `a/7`, and imaginary parts `b/11`, where
`a` and `b` are drawn uniformly from −8 through 8 with a fixed seed (`1729+n`).
The two Verin builds ran in four alternating process pairs, using eight
samples per process after warm-up. One thread, result cache disabled, and
counter-floor subtraction; setup, printing, and checks are outside the timed
region. Each inverse was checked on both sides by exact matrix multiplication.
Three additional paired runs checked every coefficient against Mathematica
15.0.0, clearing its cache before each timed call. The two sets of runs have
separate Verin timings; small differences between them are not regressions.

| Size | Verin instructions / main | Verin ms / main ms (paired) | Verin ms / Mathematica ms (paired) | Verin instructions / Mathematica |
|---:|---:|---:|---:|---:|
| 2 | 0.588× | 0.008 / 0.014 | 0.008 / 0.012 | 0.790× |
| 4 | 0.774× | 0.032 / 0.041 | 0.032 / 0.155 | 0.214× |
| 8 | 0.879× | 0.522 / 0.603 | 0.526 / 2.914 | 0.223× |
| 16 | 0.832× | 9.396 / 9.451 | 7.354 / 48.037 | 0.227× |

At size 16 the retired-instruction reduction is repeatable but the elapsed
time advantage against the baseline was not resolved in the paired run.
The two univariate symbolic controls and the rational control remained
within 1.2% of baseline instructions. Fresh Mathematica checks also compared
every A–D entry, both products with the input, and each symbolic determinant
condition. All four cases were below Mathematica on both measured metrics.
