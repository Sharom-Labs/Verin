# Near-second scaling: limits, Gröbner bases, and solving

This extends the [first near-second pass](2026-12-20-near-second-scaling.md)
with sized limit remainders, exact elimination in lexicographic order,
and algebraic fibres. We used Mathematica 15.0.0 and a release Verin
control from `f7490441`. We retained stored Mathematica points, probed new sizes
under a 10-second cutoff per call, and checked answers before using
them in a fit. The saved measurement clocks sum to 2,535 of the allowed
3,600 seconds even before subtracting shared history in resumed stores.
Like the first pass, the clock excludes builds and the measurement-lock
queue. A Verin process cutoff includes reading and printing; it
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
Neither size-32 Mathematica call completed before the cap on a retry
that was not suspended. At the largest
checked size (31), the exponential remainder took 12.7 ms versus 702 ms,
and the square-root remainder took 8.09 ms versus 335 ms. Both answers
were checked exactly. At sizes 28, 30, and 31, the elapsed slopes were
16.87/13.57 and 24.00/3.66, respectively; the instruction slopes were
5.20/6.29 and 6.33/3.43. The interval is narrow and some wall samples
were contended. These slopes describe local jumps, not a reliable
extrapolation or a checked Verin loss.

## Gröbner bases

The lexicographic cyclic ladder brackets the target between size 5
(0.109 s) and size 6 (1.704 s); there is no intervening integer size.
The original Verin path took 1.31 s at 5 and hit the process cap at 6.
The baseline fit at sizes 3, 4, and 5 gives elapsed slopes 10.82/10.07
and instruction slopes 13.45/10.35.
The new path starts in graded reverse lexicographic order for systems
in five or more variables with multiple nonlinear multiaffine generators.
Four-variable multiaffine systems keep the cheaper direct route. The new
path changes order by FGLM
when the leading ideal gives a small finite quotient. Otherwise it uses
the graded basis as generators for sugar-first lexicographic reduction.
This covers positive-dimensional ideals without treating them as finite.
The converted bases agreed exactly with Mathematica at sizes 4, 5,
and 6. At 5 Verin fell from 1.31 s to 13.6 ms; at 6 it returned a
checked basis in 8.33 s versus 1.70 s instead of timing out. The new
fit over 4–6 gives elapsed slopes 23.20/17.44 and instruction slopes
23.89/17.17. The jump at 6 still leaves this ladder behind Mathematica.

For the graded cyclic ladder, the last completed Mathematica rung was
0.139 s at size 6, and the size-7 probe hit the cap. Verin returned
the same size-6 basis in 0.392 s, retiring 1.63 B instructions versus
2.22 B. This is a wall-time loss, not an instruction-count loss.
Combining this pair with the stored checked sizes 4 and 5 gives
elapsed slopes 21.70/14.94 and instruction slopes 19.23/15.38.

The plane-curve input has a different failure mode. Baseline took 1.45 s
at degree 10 against 0.129 s, timed out at 12 against 0.470 s, finished
at 13 in 1.15 s against 0.194 s, and timed out at 14 against 1.802 s.
Probing one degree higher found a closer anchor: 0.750 s at size 15,
where the control also timed out. Mathematica itself hit the cutoff at
size 16. Over degrees 8, 11, and 13, baseline elapsed slopes were 3.13/2.87,
and instruction slopes were 2.93/3.19. The missing rungs and
nonmonotonic timings make extrapolation from those slopes misleading.
The new search recognizes a polynomial graph and maps monomials to
univariate columns over small prime fields. It uses the relations found
in a bounded weighted-degree window to propose a lex basis. For dense
images, digit lifting reuses the same modular pivots to solve successive
residuals. When its integer column bounds are not met, it can instead
combine images at distinct primes. The lift produces a candidate, not
itself a proof. A modular independence check covers the standard
monomials within the window. Pure leading
powers bound the parameter and first coordinate exponents; any
unbounded second-coordinate powers above the window must have distinct
leading parameter degrees. Each proposed relation must also vanish by
exact graph substitution. Together these checks certify the whole
reduced basis without a second exact Buchberger pass.

The final implementation returned the same reduced basis as Mathematica
at all seven rechecked sizes (8, 10–15). At the size-15 anchor it took
**0.541 s versus 0.750 s**, down from the process cap, with 2.99 B versus
2.16 B retired instructions. At size 14 it took 4.373 s versus 1.802 s,
also down from the cap but still slower. The three largest checked rungs
(13–15) give elapsed slopes 10.65/9.70 and instruction slopes 7.95/7.98.
Both engines peaked at 14 in that window, so the fit summarizes those
measurements rather than predicting a crossover. Size 10 also still
loses (1.532 s versus 0.129 s); both engines retired fewer instructions
there than at size 12, so the lone Verin wall spike is not evidence of a
complexity change.

## Solving

For the projection-and-lift ladder, the unmodified executable hit the
process cap at the 210 anchor (Mathematica 1.154 s). On the quadratic
fibres it hit the cap even at size 27; the Mathematica call there took
29 ms. For projection the last three checked control rungs were 8, 12,
and 18, giving elapsed slopes 4.09/1.16 and instruction slopes 5.29/1.39.
The quadratic control fit uses the same rungs, with elapsed slopes
4.16/1.53 and instruction slopes 4.55/1.30. Both control fits are far
below the near-second anchors because the control hit the cap at larger
sizes. Both ladders were isolating and ordering the complex roots before
returning exact indexed root values. When there is one irreducible
factor, complete index enumeration needs no comparisons across factors.
Real-root facts only ask for the real prefix. The new implementation
also remembers exact irreducibility results for repeated constructions
from larger factors, leaving small root/enclosure requests on the compact
full-isolation cache. Enclosures and recorded root-isolation certificates still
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

The final lazy-root path matched the complete indexed graph at all nine
checked sizes, including both near-second anchors. The quadratic size
169 was interpolated from stored sizes 140 and 210; its Mathematica time
was then measured live. The projection anchor and the other quadratic
reference timings were reused.

| Graph | Anchor | Verin / Mathematica wall (s) | Retired instructions (M) | Fit sizes | Wall slopes (V/M) | Instruction slopes (V/M) |
| --- | ---: | ---: | ---: | --- | ---: | ---: |
| Projection and lift | 210 | 0.0576 / 1.154 | 229 / 5433 | 93, 140, 210 | 2.72 / 1.88 | 2.31 / 1.92 |
| Quadratic fibres | 169 | 0.0438 / 1.394 | 247 / 3974 | 140, 169, 210 | 3.07 / 1.95 | 2.05 / 1.92 |

At quadratic size 210, the final path also completed in 0.259 s versus
the stored 1.549 s, against the control's process cap. Single-sample wall
times at 140 and 169 are not monotonic; the instruction fits are the more
stable signal. Neither fit establishes asymptotic scaling.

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
