# Changes

What changed for users of Verin, newest first. Wrong answers and claims that
counted as proved although they are false come first: check there whether a
result that you already have is affected.

## Unreleased

### False claims that were accepted

- A piecewise value whose later test is undefined took the next branch in the
  exact check, and the negation of an undefined condition counted as true.
- A test that may be undefined, such as `0 ∈ {0, 1/x}`, was passed over by the numerical
  check when a later operand is false, and the next branch was compared instead.
- `discriminant(x + log(y), x)` was 1 without the condition `y ≠ 0`, and was
  accepted as proved.
- The algebra checker read infinities and matrices as commuting numbers, so
  `(x + 1)*c - c = c*x` was proved also for a `c` that may be infinite.
- A solution, limit, expansion, or antiderivative outside the domain declared for its
  variable could be certified: `{0, 2}` for `x^2 = 2*x` with `x` in `Interval(0, 1)`.
- A list of roots that lacked a root, or had a wrong multiplicity or index, counted as
  numerically checked.
- `(x^2 - 1)/(x - 1) = x + 1` without its condition passed the numerical check. Claims of
  equal values are now also tried at their poles, where these are easy to find.
- The checks of matrix results passed over points where the input has no value: `[1]` was
  accepted as the echelon form of `[1/x]`. They now also look at such points.
- Two different claims could share the text under which Lean's verdict is stored.

### Wrong answers corrected

- `integrate(exp(-sin(x))*sin(x)*cos(x), x)` was `-exp(-sin(x))*sin(x)`, and the same for
  other `u*exp(-u)*derivative(u, x)`. The answer is `(-sin(x) - 1)*exp(-sin(x))`.
- Assuming `x > 0` simplified an integrand or the body of a limit as if the bound `x`
  were positive, and a custom rule for `x` also rewrote bound symbols.
- A condition on a bound symbol, such as `x ≠ 0` in a limit in `x`, moved outside the call
  that binds it.
- A sum or product over `{1/y}` whose body does not use its index lost the condition
  `y ≠ 0`: the sum of 1 was 1.
- `gcd(log(y), x)` was 1 without the condition `y ≠ 0`, and the elements of a Gröbner
  basis lost the conditions of coefficients that they don't show.
- Antiderivatives lost where the integrand's parameters are defined if its terms canceled:
  the integral of `(x + 1 + log(y) − log(y))·sin(x)`, when written so that the logarithms
  cancel only after expanding, had no condition `y ≠ 0`.
- `limit(log(y)/x, x, to=infinity)` was 0 without the condition `y ≠ 0`, and so was the
  limit of a constant at `x → 1/y`.
- The series of `1 + x⁹/y` up to `x⁵` was `1 + O(x⁶)` without the condition `y ≠ 0`.
- The factor `L` of the LU decomposition of `[1/y]` was `[1]`, and the limit of `1/x + 1/y`
  from the left `-∞` in the evidence that `x → 0` has no limit, both without `y ≠ 0`.
- The remainder of a series could lack a logarithm: `log(x)` through `x^-1` had `O(1)`.
- An equivalent was put into a power that varies: `(Gamma(x)/Stirling(x))^x` tends to
  `exp(1/12)`, not to 1.
- The order of matrix factors was lost when collecting terms and when contracting
  conjugate waves: `A*B + A*C` became `(B + C)*A`.
- Some elementary integrals with an exponent such as `(log(x)^2 + 1)/log(x)` were reported
  as not elementary.
- `degree(sin(x), x)` was 0. It now says that this is not a polynomial in `x`.
- Conditions were lost where an echelon form, a positive matrix power, a resultant, or a
  factorization cancels a part, and where a function ignores its argument.
- A rule fired where its condition is undefined: `f(a) → g(a)` under `1/a = 1/a` rewrote
  `f(x)` at 0, too.
- Assuming a condition dropped a branch whose test is false only where it has a value: with
  `x` real, `1` if `x^-2 < 0`, otherwise `2`, became `2` for `x ≥ 0`, also at 0.
- Assuming `p ∈ S` for a piecewise `p` whose branches all lie in `S` changed nothing, though
  it also says that some branch is chosen.
- Assuming `0 ∈ {0, 1/a}` lost the condition `a ≠ 0`.
- `distribute_piecewise` skipped a test that is false only where it has a value: with `x`
  real, `1 +` (`1` if `x^-2 < 0`, otherwise `2`) became 3, also at 0.
- Putting `1/a` in for `x` in `1` with the condition `x ≠ 0` gave `1` without `a ≠ 0`.
- A condition of a later operand of `And`, `Or`, or `Implies` became one of the whole, so
  a piecewise value was undefined also where an earlier operand decides its test. A rule
  could also fire at a point where only an unread operand is undefined.
- Two deferred calls whose content hashes agree could share one result. A hash now
  only says where to look, and contents decide.

### Integrals

- `integrate` finds more elementary integrals with tangents, arctangents, hyperbolic
  functions, and products of waves with exponentials or logarithms: `x*tan(x)^2`,
  `x/cos(x)^2`, `x*arctan(x)^2`, `(1 + x*cos(x))*exp(sin(x))`, and, in cases for `a`,
  `x*exp(a*x)/(1 + a*x)^2`.
- More integrals that stay say why in `incomplete_parts()`: `exp(sin(x))`, `x*tan(x)`, and
  `arctan(x)^2` have no elementary antiderivative. With parameters, as in `exp(a*x^3)`,
  the reason names the values for which this isn't proved.

### Errors, endless loops, and memory

- A Ctrl-C that Python code had already handled could also stop the next call, such as
  one in an `except KeyboardInterrupt:` block.
- Numerical checks at points where a part of the expression is as large as `exp(2^60)`
  could exhaust the memory or end the process. They now stay undecided.
- Modular gcds of high degree could run forever, and the heuristic gcd and resultants of
  polynomials with huge exponents exhausted the memory.
- Groebner bases in nine or more variables failed.
- Integers beyond 4,300 digits return to Python, and printed Python code can hold them.
- The exact check of a sum of two piecewise values raised an error where two branches
  have conditions that exclude each other.
- A condition that is undefined at a match, or a name that is not ASCII, raised an
  unrelated error or panicked.
- `limit` of a difference that is zero, which its expansion doesn't show, such as
  `sin(x) + artanh(1/x + exp(−x))` minus itself when written out, exhausted the memory.
- Limits whose value is a large constant with repeated parts did not end.

### Speed

- Gröbner bases of larger systems use the F4 algorithm: Katsura 7 is 10 to 20 times
  faster in the graded orders, and some systems that took more than ten seconds take
  less than one. A few systems of medium size take up to three times as long.
- Recording a Gröbner basis of a larger system is mostly 2 to 20 times faster, and far
  more for some. The recorded cofactors of such a system are different ones than before.
- Factoring sparse polynomials in three or more variables is up to 60 times faster, and
  factoring long polynomials in one variable up to 1.5 times.
- Resultants of dense polynomials with two or more parameters are 2 to 100 times faster
  from degree 3.
- The gcd of polynomials with integer coefficients is about twice as fast, and 9 to 50
  times for a common factor of degree 40 to 700 with coefficients of 40 bits.

### Printing

- Operands of matrices and rings keep their parentheses: `(x + 1)·A` printed as `x + 1·A`.
- The numbers in a LaTeX denominator are separated: `5·2^20000` read as a power of 52.

### New answers

- With `minimum_evidence="lean_certified"`, Lean now certifies that the answer to an
  equation is right and complete also for irrational and complex roots, and for equations
  with letters, with every case: `x^2 - 2 = 0`, `x^2 + x + 1 = 0`, `a*x = 1`, and
  `a*x^2 + b*x + c = 0`. Until now this needed rational roots and no letters.
- If Lean proves only that the listed values are solutions, and not that there are no
  others, certifying still raises `InsufficientEvidence`, and the message says so. The
  message also names any other reason why Lean has no proof.
- `integrate` finds elementary integrals of functions with roots by Trager's algorithm when every
  other method leaves them. The integral of `x/sqrt(x^4 + 10*x^2 - 96*x - 71)` is a
  logarithm, and so is that of `(x^2 - 1)/(x*sqrt(x^4 + a*x^3 + x^2 + a*x + 1))`. Nothing
  says yet when such an integral is not elementary.
- Integrals in which `elliptic_integral_first_kind`, `elliptic_integral_second_kind`, or
  `elliptic_integral_third_kind` contains the variable in its amplitude can be checked numerically.
- `limit` keeps the later terms of special functions where the leading ones cancel:
  `Gamma(x + 1/2)/Gamma(x) − sqrt(x)` tends to 0 at infinity, and
  `x·(J₀(x)² + Y₀(x)²)` to `2/π`. No Lean theorem states these limits yet, so nothing
  marks them as proved.
- `limit` finds that `x + sin(x)` tends to infinity, and that `x·sin(x)` and
  `a·sin(x) + b·cos(x)` have no limit, with the bounds between which they oscillate.
