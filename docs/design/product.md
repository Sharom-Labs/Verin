# Discrete products

Designed, not implemented. The approved `e.product(variables, over)` design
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
