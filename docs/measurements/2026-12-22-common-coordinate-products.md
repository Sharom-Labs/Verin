# Exact products in a shared polynomial coordinate

At size 36 the five-second `gcd_multivariate` watchdog was expiring
before GCD began. Sampling the process put the time in the untimed input
expansion, sorting and merging the term products of large integer
polynomials. A dense mixed-radix convolution prototype finished in an
isolated native driver but still hit the watchdog at benchmark priority;
it is not part of the change.

For large lexicographic products, try the existing derivative proof that
each input depends only on an integral linear form. If both proofs give
the same form `t = x0 + sum(wi*xi)`, multiply the exact one-variable
restrictions and substitute `t` into the product. Substitution is a ring
homomorphism, so the result is the full multivariate product, not a
specialization. The coefficients of the restrictions need not have any
particular form, and the weights can be signed and nonunit. Unproved or
different directions and overly large output bounds take the original
multiplication path.

## Five-second public sweep

The control is the previous GCD build; the candidate uses the same
`gcd_multivariate` requests, including expansion inside the watchdog but
outside the operation timer. Both sides ran at benchmark priority with
three alternating fresh processes per size, no warm-up and no disk
cache. The operation numbers below are medians. A timeout is a process
observation, not a GCD timing.

| Size | Control GCD (ms) | New GCD (ms) | Control → new (M instructions) |
|---:|---:|---:|---:|
| 25 | 49 | 81 | 221 → 221 |
| 30 | 115 | 106 | 398 → 393 |
| 33 | 183 | 149 | 539 → 533 |
| 36 | 3/3 processes capped | 269 | — → 732 |
| 40 | 3/3 processes capped | 395 | — → 1,128 |

All candidate invocations completed. The instruction counts in the
common range are effectively unchanged because the change targets
expansion, not the measured GCD. A separate size-36 invocation including
output took 0.448 s end to end. It matched all 9,139 coefficients of
`(1+x+y+z)^36+1` calculated by an independent multinomial construction.
The same coefficient-by-coefficient check passed at 25, 30 and 33.
The polynomial regression covers signed weights, unequal input degrees,
cancellation of coefficients, and an added term that breaks the shared
coordinate without changing the leading terms.
