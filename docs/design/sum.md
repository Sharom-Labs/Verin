# Discrete sums

The approved `e.sum(variables, over)` design
sums over a countable set (or an inclusive integer range given as `(a, b)`).
The order matters for conditional convergence. Integer sets use increasing
order; a two-sided sum requires each tail separately, not a principal
value. Sets without a natural order require absolute convergence.

## Results (decision approved 2026-12-18)

A partial-sum limit may be a finite value, a signed infinity, a piecewise
answer, or an unevaluated sum if the engine cannot decide. When it proves
that no limit exists, the result is a [`NoLimit`](limits.md#outcomes) value
with evidence, not an exception. For example, over the nonnegative integers,
the partial sums of `(-1)**n` alternate between 1 and 0. The same value
convention applies when order dependence is proved for a sum with no natural
order. An uncountable `over` is still an invalid input, not a nonexistence
result.

See also [discrete products](product.md).

## Implementation status

Shared Rust, Python and C operations bind indices in a canonical lambda.
The one-line call `sum(body, index, over)` uses the index name supplied by
the caller and round-trips through the parser. The name belongs to the
presentation, not to equality or hashing; the pretty and LaTeX printers and
`NoLimit` results use it as well. Free-symbol queries and substitution
leave the bound slots alone. Finite integer ranges and finite sets of
provably distinct members are evaluated exactly; an empty sum is zero.
The closed-form methods use Newton's forward-difference basis for polynomial
summands, exact ratios for geometric progressions, and partial fractions in
integer-shift orbits to detect rational antidifferences. The rational method
proves the absence of poles on the integer path it uses. Symbolic bounds must
be integers, and empty intervals return zero. Geometric tails are decided
separately on a two-sided integer set; an oscillating one-sided progression
can return `NoLimit` with oscillation bounds. Undecided sums retain the
scoped expression; for a proved `NoLimit`, Python's deferred sum exposes the
`NoLimit` value after `.evaluate()`. Small univariate rational answers are
normalized by the usual factorizer. A positive harmonic tail has signed
infinite sum by integral comparison.

Sums are deferred. `.numeric()` uses the bound summand directly without
forcing or reusing its symbolic result. It encloses finite terms separately
and adds their enclosures. For proved geometric tails (including sums of
contracting progressions), it encloses a finite prefix using ball arithmetic
and bounds the absolute remainder; on two-sided integer sets it does this
for each tail. Positive decreasing inverse powers of nonvanishing affine
indexes use an integral-test bound, refined by Euler–Maclaurin with an
explicit integral bound on the remainder. It reports `PrecisionNotReached` when it cannot certify the
requested precision. No new Lean evidence level is claimed.

For right-infinite integer ranges, a rational summand with a proved
partial-fraction decomposition and no poles on the range can use its finite
antidifference directly: every inverse-power term at the upper boundary
has limit zero. Expanded quadratics with rational roots also participate.
When the terms do not telescope, the sum of the simple-pole residues controls
harmonic divergence. The convergent simple-pole part uses a difference of
digamma values, and higher-order poles use Hurwitz zeta (including the even
Riemann zeta evaluations). The alternating method pairs adjacent terms in
place. The unpaired last term tends to zero, so this does not rearrange a
conditionally convergent sum.

A polynomial times a geometric progression uses the polynomial's finite
differences in the binomial basis. The resulting moments are valid only for
`abs(r) < 1`; a symbolic result retains that condition and any restriction
needed to define the original terms. Where growth or oscillation is proved
instead, the result is signed infinity or `NoLimit`, respectively. These are
symbolic methods; they do not use `.numeric()` as a convergence test.

Factorial hypergeometric terms can use a bounded Gosper search. Factorial
recurrence gives the exact shift ratio; the rational witness `R(k)` satisfies
`R(k+1) t(k+1) - R(k) t(k) = t(k)`. The range checks are separate: the
primitive must be defined at the needed endpoints, removable poles are
canceled before endpoint evaluation, and the infinite method requires an
eventually contracting factorial ratio. The existing recording mechanism
stores the witness and permits exact replay without searching for it again.

The first-order WZ convolution method recognizes the factorial form of
`binomial(n,k) binomial(m,k+t)` over `0 .. n`, with integer `n,t >= 0`
and `n+t <= m`.
The identity is proved with `n` and `m` independent before specializing, so
it also gives the square sum. Its recorded certificate includes the rational
multiplier of the normalized shifted summand; replay checks its cleared
polynomial identity. This is not a complete Zeilberger search for arbitrary
definite sums. No new binomial notation or Lean evidence level is claimed.

The power-series method inverts the existing complete Maclaurin term
formulas, not a sampled prefix. Factorial series for exponential and the
trigonometric and hyperbolic pairs converge absolutely. The logarithm series
returns `-log(1-x)` on `abs(x) <= 1` with `x != 1`; the boundary is justified
by Dirichlet convergence and the radial limit, without rearranging terms.
At `x = 1` the concrete series diverges positively. A returned symbolic
value retains its exact convergence condition.

### Bounded creative telescoping

For supported proper factorial summands on `k = 0, …, a*n+b` with
nonnegative integer `n`, their reciprocal endpoint factorials give a
finite-support extension. The engine can search for a linear recurrence
of order at most two and coefficient degree at most five. It places all
shifted summands over a common factorial term and solves a bounded exact
linear system for a telescoping flux. The existing recording interface
exposes the recurrence coefficients (in ascending shift order) and the
rational certificate multiplying the last shifted summand. At removable
poles of that quotient, the underlying polynomial times the common
factorial term defines the flux. Replay checks the exact polynomial
identity and finite-support conditions, not the linear search.

A first-order recurrence can identify a closed form if the engine can
prove the proposed term has the same shift and agrees with enough
explicit initial sums. In particular, a zero leading coefficient cannot
be used to propagate an initial value. If the nonsingular tail or the
required initial sums cannot be proved, the sum remains unevaluated; the
recorded recurrence is still available. A recorded recurrence alone does
not make the sum complete.

A first-order quotient of rational polynomials may close as a product of
Gamma ratios. Exact linear factors (including their multiplicities) give
the Gamma arguments. The tail starts beyond every possible integer pole;
any earlier values must come from separately evaluated finite sums.

The parameterized first-order method uses a joint rational polynomial
ring in the recurrence index, summation index and independent parameters.
It finds a flux by exact division and checks the cleared identity by
multiplication on replay. The current support and initial-value checks
cover the two-weight binomial theorem, Vandermonde and a pole-free Gamma
form of the terminating Saalschütz sum. The binomial identity specializes
at zero weights as a polynomial identity. Raw Vandermonde factorials
retain their domain `n <= r <= m`; an explicit zero extension also covers
empty support and the first nonempty sum after a singular step. The
Saalschütz Gamma form uses positive real parameters `a`, `b`, `h`, with
`c = a + b + h` and a nonnegative integral upper bound `n`.
