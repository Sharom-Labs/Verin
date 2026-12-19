# Prefer lower sugar within a graded Gröbner step

Fraction-free Gröbner computations still process the least total degree
first in a graded order. When pairs have that same degree, choosing the
lower sugar first can avoid growing intermediate coefficients through
cancellations on pairs with larger homogenized degrees. The monomial
order still breaks ties. Lexicographic elimination and field arithmetic
keep their existing ordering.

The graded-lexicographic Czichowski workload took **2,561,738,256 →
471,935,805 retired instructions (5.43×)** over five fresh process pairs
with three runs per process. All eleven stored Gröbner answers matched.
No slowdown was detected in this group. These counts use the original
comparison base, before the separate buffer-reuse change; that change
alone did not measurably affect the graded Czichowski workload.
