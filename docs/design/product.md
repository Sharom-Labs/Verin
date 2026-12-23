# Discrete products

The approved `e.product(variables, over)` design
uses the same countable sets and inclusive integer ranges as [sums](sum.md).
Over an ordered range noncommuting factors multiply in that order. An
unordered set with noncommuting factors remains an invalid input.

## Results (decision approved 2026-12-18)

An infinite product is the limit of its partial products, including when
that limit is zero. It may be a value, a piecewise answer, or an unevaluated
product if the engine cannot decide. When it proves that the partial
products have no limit (for example, repeated factors of −1), or that an
unordered product has no order-independent value, it returns a
[`NoLimit`](limits.md#outcomes) value with evidence, not an exception.

## Implementation status

Shared Rust, Python and C operations evaluate finite folds over inclusive
integer ranges and supported finite sets. Integer sets use increasing order;
other sets require commuting factors. An empty product is one. An undecided
product retains an alpha-equivalent scoped expression, with one-line, pretty,
and LaTeX output. A geometric progression uses its exact exponent sum;
rational functions with exposed affine factors and applicable nonnegative
factorial arguments use factorial ratios. A provably decaying geometric
sequence of factors yields a zero partial-product limit. Repeated factors of
−1 have a proved `NoLimit` outcome; no limit is asserted for unrecognized
factors.

On right-infinite integer ranges, a product of rational affine factors first
checks that every denominator is nonzero on the range. A numerator zero then
forces the partial products to be eventually zero. Otherwise the degree and
scale determine the leading growth; when those balance, the first inverse
power of the index decides power growth or decay. In the remaining balanced
case the gamma-ratio limit is nonzero and the gamma values at the starting
shifts give its magnitude. An eventual sign flip is tracked separately from
magnitude, so a shrinking alternating product still tends to zero while a
nondecaying alternating product has `NoLimit`.

Small sums of rational factors, such as `1 - 1/n^2`, can first be put
over a shared denominator and split into rational affine factors. This
retains the original denominator's pole check and feeds the same
factorial-ratio or gamma-ratio method, rather than a separate product table.
