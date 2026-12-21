# Fused integer updates for the graded Gröbner certificate

Compared with `a5c3d575` (`lane-a-exact-graded-lex`). This change targets
exact S-pair elimination after rational reconstruction, not the modular
lifting heuristic. The verifier already uses Gebauer–Möller pair pruning;
this change preserves its pair selection and does not add a probabilistic
acceptance path.

## What changes

An overlapping matrix column needs `s*a - m*b`, with `s = 1` when the
current row need not be scaled. The old path computed and combined two
integer products. The new path accumulates the two signed products directly
into a single limb buffer when they fit, avoiding a separate product and
subsequent addition or subtraction. Small inputs and wide product spans use
the existing integer operations. The bound also limits work between
cancellation checks.

Packed monomial keys omit the first exponent, which is recoverable from the
total degree and all the other exponents. At equal degree, if the stored
exponents all agree, the first must agree too. Otherwise the last differing
exponent still decides graded reverse lexicographic order. Each stored field
is additive and is at most the total degree; the existing degree guard
therefore still prevents carries between fields. This lets eleven-variable
nonhomogeneous inputs, including Katsura 10, attempt the packed modular
route after homogenization adds one variable.

## Why acceptance is still exact

For each row update, let `B = 2^64` and `k` be the larger sum of operand limb
counts. Both products have magnitude below `B^k`, so the magnitude of their
signed sum is below `2 B^k`. The `k + 1`-word accumulator is therefore wide
enough to recover both the exact sign and the exact magnitude from its
residue modulo `B^(k+1)`. Each inner iteration propagates the high word and
any carry or borrow. The omitted scale is exactly one. If the buffer would
exceed its limit, the ordinary exact arithmetic computes the same update.

No reducer, multiplier, normalization, or zero test changes. Each checked
S-pair must still have an exact standard representation: the row update
cancels a pivot using a nonzero scale, introduces only lower columns, and
must finish with no nonzero unreducible column. The product and chain
criteria account for the pruned pairs. Exact reduction of the generators
proves `I ⊆ J`, where `I` is the homogeneous input ideal and `J` is generated
by the candidate. The leading monomials of the candidate are witnessed by
actual ideal elements modulo a prime; their construction uses only row
operations on the modular input multiples. In each degree the rank over
that prime is no larger than its rank over the rationals. Consequently
`H(Q/I) ≤ H(Fp/Ip) ≤ H(Q/J)`, while the exact inclusion gives the reverse
inequality. Equality in every degree gives `I = J`. This argument does not
require assuming that the prime is lucky or that agreeing primes imply a
rational identity. Dehomogenization occurs only after certification.

## Measurements

Optimized single-process integer grevlex runs with the engine cache disabled.
Trial order alternated between control and candidate. Every completed trial
produced the same full basis byte-for-byte as the first control, comparing
all exponents and integer coefficients outside the timed region. The table
uses medians; retired instructions are less sensitive to concurrent work
than wall time.

| Input | Pairs | Basis rows | Wall s, control → candidate | Billion instructions, control → candidate | Change |
|---|---:|---:|---:|---:|---:|
| Cyclic 4 | 5 | 7 | 0.000056 → 0.000053 | 0.000427 → 0.000425 | −0.6% |
| Cyclic 6 | 5 | 45 | 0.02013 → 0.02026 | 0.281 → 0.297 | +5.7% |
| Cyclic 7 | 3 | 209 | 5.792 → 5.263 | 76.44 → 69.79 | −8.7% |
| Katsura 8 | 3 | 143 | 4.119 → 3.314 | 56.86 → 49.48 | −13.0% |
| Katsura 9 | 3 | 272 | 39.559 → 32.640 | 539.58 → 457.25 | −15.3% |

Separately, builds with the same dependencies and a timer around just the
exact verifier agreed on the same full outputs. In two alternating pairs
per input, the median certificate time fell from 3.286 to 2.924 s for Cyclic
7 and from 2.952 to 2.665 s for Katsura 8. The small Cyclic 6 control used
more instructions without a material wall-time change. The improvement is
not uniform across input sizes.

### Katsura 10

This case did not reach the certificate. Tracing the first modular image
showed 407 accumulated rows and 295,516 stored terms by the end of degree 7.
The degree-8 batch of 128 targets hit the symbolic planning limit. The
optimizer declined and the public call continued in the exact sparse
Buchberger reducer; a stack sample confirmed that fallback. Making the
exact certificate faster cannot address this earlier bottleneck. No limits
were raised to get these measurements.

The control's 240 s run and the candidate's 360 s run both reached their
deadlines with no basis. These are lower bounds from different caps, not a
speed comparison or an output agreement claim.

After updating the integer arithmetic dependency, one optimized rerun each
of Cyclic 7, Katsura 8 and Katsura 9 returned the same complete bases, at
69.85, 49.57 and 457.77 billion instructions respectively.
Katsura 10 again reached its deadline without a result in a 120 s check
with those updated dependencies.

## Verification

The fused integer sum was checked against separately computed products,
including a wide signed cancellation to −1. The regular arithmetic and
polynomial suites passed under calibrated timing, and the slow polynomial
suite passed, including the independent exact Gröbner cross-checks. All
101 solving tests, the relevant algebra and C tests, and 125 Python tests
against the rebuilt extension passed. Workspace formatting and strict
all-target Clippy passed for arithmetic, polynomials, and solving.
