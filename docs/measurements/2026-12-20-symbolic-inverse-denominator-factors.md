# Reusing denominator factors in symbolic inverses

The generic complex-symbolic inverse used to recompute a polynomial GCD
against the whole determinant for each entry, even after a previous
cancellation had exposed a factor. Subsequent entries can reduce against
those exact factors independently, including when the factors are repeated.

Three alternating before/after rounds, with twelve warm samples per
engine per round, compared the four `TimeInvGE` programs against
Mathematica 15. The engines ran with one benchmark thread and the Verin
result cache disabled. The table gives medians of the round medians;
Verin instruction counts subtract the empty harness. Every result was
checked against Mathematica in every round. A separate interleaved Verin
run also matched the complete output byte for byte before and after.

| Case | Before instructions | After instructions | Mathematica instructions | Before µs | After µs | Mathematica µs | After/Mathematica instructions |
|:-----|--------------------:|-------------------:|-------------------------:|----------:|---------:|---------------:|-------------------------------:|
| A | 906,945 | 909,997 | 1,787,802 | 58.4 | 59.0 | 135.5 | 0.509× |
| B | 938,091 | 938,986 | 1,848,749 | 58.1 | 58.0 | 142.5 | 0.508× |
| C | 403,659 | 403,573 | 269,926 | 26.6 | 26.0 | 28.0 | 1.495× |
| D | 3,174,735 | 1,760,024 | 2,266,080 | 219.0 | 123.4 | 173.0 | 0.777× |

D retired 44.6% fewer instructions and moved from above to below
Mathematica on both metrics. A and B stayed within 0.4% in instructions.
C is a numeric complex inverse; it does not take the changed polynomial
path and still retires more instructions than Mathematica.
