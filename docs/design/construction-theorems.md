# Theorems about construction

State: proved in Lean and audited. No rule cites one of them yet, so
nothing that Verin shows as proved rests on them. The
[census](construction-proof-census.md) says what each rule still needs.

An undefined value is `none`, and a strict call with an undefined argument is
undefined. So a theorem about a call with any number of arguments says what
happens to its domain, not only to its value.

| Module | Statements |
| --- | --- |
| `ListEvaluation`, `ListFlatten`, `ListIdentities`, `ListPermutation` | Strict sums and products of any length: flattening, dropping 0 and 1, reordering; flattening of `And` and `Or`, which stop at the first operand that decides |
| `ListGuards`, `ListBinderGuards` | Moving the conditions of arguments to the result, merging and dropping conditions, conditions under a quantifier |
| `ListGuardCongruence`, `ListStrictCalls` | Rewriting arguments under a condition, and keeping a call with a condition. That the new arguments agree where the conditions pass is a hypothesis. |
| `ListComponents`, `ListFacts` | Sign, absolute value, real and imaginary part, and phase of sums and products of any length; what is known of a sum or a product from its arguments |
| `RootListing`, `BinomialRoots`, `FactorRoots` | `root(p, i)` as an entry of the ordered list of all complex roots: canonical polynomial, `a x + b`, `a x^n + b` in radicals with the index, a root of a factor |
| `Quantities` | Naming a kind twice; the difference of two absolute temperatures |
| `RoundedNumbers` | One rounding of an exact value: at most `p` bits, the error, the side, and enclosures whose ends round alike. Not that the code computes this rounding. |
| `SeriesClasses` | When two printed series `T + O(R)` stand for the same functions |
| `MixedPartials` | The order of two partial derivatives doesn't matter where the function is differentiable nearby and its derivative is differentiable at the point |
| `FactorialConstruction` | Values and ratios of factorials |

The functions themselves have a few facts with them: `gammaPositive`,
`gammaDomain`, and `gammaPositiveDomain` (the gamma function without a value at
its poles), `lambertWPositive`, `errorFunctionReal` and its two siblings,
`kroneckerNatural`, `numberMembership`, and `testsFromDifference`.

For `f(x, y) = x y (x² - y²)/(x² + y²)` with `f(0, 0) = 0`, both mixed partial
derivatives exist at the origin, and one is 1 and the other -1. So
`mixedPartialsCommute` needs its hypotheses.
