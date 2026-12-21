# Near-second scaling: limits, Gröbner bases, and solving

This extends the [first near-second pass](2026-12-20-near-second-scaling.md)
with sized limit remainders, exact elimination in lexicographic order,
and algebraic fibres. We used Mathematica 15.0.0 and a release Verin
control from `f7490441`. We retained stored Mathematica points, probed new sizes
under a 10-second cutoff per call, and checked answers before using
them in a fit. A Verin process cutoff includes reading and printing; it
is not a measured runtime. A stopped kernel is retried, not counted as
a polynomial cutoff. Slopes are local log–log fits to three checked
sizes, not estimates of asymptotic complexity.

## Limits

The radical sum reached the band, and both engines returned 5220 at
size 144. Verin spent 2.79 ms versus 894 ms independently checked. Over
sizes 64, 96, and 144, the Verin/Mathematica elapsed slopes were
1.98/0.88 and the instruction slopes were 1.22/0.93. The single-sample
elapsed fit is more sensitive to contention than the instruction fit;
neither calls for changing the limit algorithm at this anchor.

Neither Taylor-remainder ladder has a measured target-band point.
The initial size-32 calls hit the process deadline; retries included
kernel suspensions, so the cutoff is not confirmed. At the largest
completed size (30),
Mathematica took 87 ms for the exponential and 200 ms for the square
root. Verin returned the same exact rational values at the checked
rungs and operated in less than 3 ms there. The nearby Mathematica
exponential points are nonmonotonic in both seconds and instructions,
so the fitted wall slopes at 22, 26, and 28 (−2.14/−4.64) and
instruction slopes (−0.42/−5.51) are not useful growth predictions. In the
binomial fit at 26, 28, and 30, the elapsed slopes are 4.27/1.03 and
the instruction slopes are 1.35/0.31; three adjacent sizes make the
elapsed exponent especially sensitive to one sample. Neither family
shows a checked Verin loss.

## Gröbner bases

The lexicographic cyclic ladder brackets the target between size 5
(0.109 s) and size 6 (1.704 s); there is no intervening integer size.
The original Verin path took 1.31 s at 5 and hit the process cap at 6.
The baseline fit at sizes 3, 4, and 5 gives elapsed slopes 10.82/10.07
and instruction slopes 13.45/10.35.
The new path starts in graded reverse lexicographic order for systems
with multiple nonlinear multiaffine generators. It changes order by FGLM
when the leading ideal gives a small finite quotient. Otherwise it uses
the graded basis as generators for sugar-first lexicographic reduction.
This covers positive-dimensional ideals without treating them as finite.

The plane-curve input has a different failure mode. Baseline took 1.45 s
at degree 10 against 0.129 s, timed out at 12 against 0.470 s, finished
at 13 in 1.15 s against 0.194 s, and timed out at 14 against 1.802 s.
Over degrees 8, 11, and 13, baseline elapsed slopes were 3.13/2.87,
and instruction slopes were 2.93/3.19. The missing rungs and
nonmonotonic timings make extrapolation from those slopes misleading.
The new search recognizes a polynomial graph and maps monomials to
univariate columns over small prime fields. It uses the relations found
in a bounded weighted-degree window to propose a lex basis. Modular
reconstruction does not certify the result: each proposed relation must
vanish by exact graph substitution, every input must reduce to zero,
and an exact Buchberger pass must return the same reduced basis.

## Solving

For the projection-and-lift ladder, the unmodified executable hit the
process cap at the 210 anchor (Mathematica 1.154 s). On the quadratic
fibres it hit the cap even at size 27; the Mathematica call there took
29 ms. For projection the last three checked control rungs were 8, 12,
and 18, giving elapsed slopes 4.09/1.16 and instruction slopes 5.29/1.39.
There are only two nearby checked quadratic control rungs (12 and 18),
so a three-point local control fit is unavailable. Both ladders were
isolating and ordering the complex roots before
returning exact indexed root values. When there is one irreducible
factor, complete index enumeration needs no comparisons across factors.
Real-root facts only ask for the real prefix. The new implementation
also remembers exact irreducibility results for the repeated root-node
constructions. Enclosures and recorded root-isolation certificates still
request actual isolation boxes.

The high-degree checks prove that the equations define the same ideal
as the univariate projection and its polynomial lift, and that the
projection is square-free. They then check every root index and its
corresponding lifted tuple. This verifies the complete solution set
without converting the two engines' different orders of non-real roots.

Before caching irreducibility across root constructions, a prototype
completed projection size 210 in 6.478 s versus the stored 1.154 s,
and quadratic size 140 in 7.332 s versus 0.692 s. Both controls hit
the process cap. The prototype still hit the cap at quadratic size 210
(Mathematica 1.68 s in that run). The largest checked three-point fits
were 5.85/1.88 elapsed and 6.09/1.92 instructions for projection
(93, 140, 210), and 2.46/1.94 elapsed and 2.56/1.73 instructions for
quadratic fibres (27, 93, 140). These fits include the prototype's
high-degree slowdown; they are not fits for the final cache change.

## Other sized checks in the area

- The independent-circle ladder already has a stored Mathematica anchor
  at 13 (1.095 s). The unmodified solver returned a partial set, not a
  checked speed result. In the separate grid change, independent exact
  enumeration verified all 8,192 tuples at 13 and all 16,384 at 14.
  At 13 the candidate took 48.1 ms and 178 M instructions, versus the
  stored 1.095 s and 3.337 B instructions. Fitting the independently
  checked sizes 9, 12, and 13 against the stored reference gives
  elapsed slopes 7.08/9.10 and instruction slopes 8.07/7.06. These
  are local fits to exponential output growth, not power laws.
- The previous Katsura comparison already has a checked graded size-6
  point (0.241/0.916 s). It also brackets the lexicographic target
  between 5 and 6 (Mathematica 0.432/5.471 s). No integer point is closer.
  The previous paired fits use sizes 4–6 for lexicographic and 5–7 for
  graded, not the much older, separately clocked samples. The lexicographic
  wall fit is 16.65/11.77, the instruction fit is 16.13/11.52, and the
  graded fits are 14.78/13.55 on wall time and 13.78/13.13 on
  instructions. These high exponents describe
  a few discrete system sizes, not polynomial complexity bounds.
- Mathematica's largest completed Katsura solve observation is 0.408 s
  at 5; it hit its process cap at 6. Result checking at size 5 was
  inconclusive, so neither engine gets a speed verdict there. The earlier
  checked sizes 2, 3, and 4 give elapsed slopes 7.74/5.69 and
  instruction slopes 6.54/4.61, too far from a near-second anchor to
  extrapolate reliably.
