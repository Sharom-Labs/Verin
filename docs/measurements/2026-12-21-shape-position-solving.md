# Shape-position solving beyond the exact conversion limit

This branch changes how polynomial systems are solved when a zero-dimensional ideal's quotient is
too large for exact Krylov elimination. It also changes how the
non-real roots of the resulting high-degree elimination polynomial are
isolated. The control is release `854b550b`, which already includes the
modular order conversion for quotients of dimension 32–64
([lexicographic order conversion](2026-12-21-lexicographic-order-conversion.md)).
The candidate is that control plus this branch.

## What changed

- **Lexicographic bases above the exact limit.** Before this branch, a quotient larger than the
  exact FGLM limit (64, or 192 for mixed multiaffine systems) fell back to
  direct Buchberger. Now, if the ideal is in shape position, the
  reduced basis `{x_i - a_i(t), h(t)}` is computed from Krylov images of
  multiplication by the last variable, modulo word primes.
  - The normal forms needed at every prime come from one reduction
    program. That program depends only on supports, so it is built once
    and then replayed with word arithmetic.
  - Chinese remaindering and rational reconstruction only *propose* a
    basis. The basis is accepted only if all of the following hold:
    - its leaders are coprime, so it is a Gröbner basis of the ideal `J`
      it generates;
    - every input generator reduces to zero;
    - both quotients have the certified graded dimension, so `I = J`.
  - A singular image at the first word prime declines the route.
    In shape position the Krylov matrix is invertible over the rationals,
    so a singular image almost surely means the last variable does not
    separate the zeros. The general change of order then applies.
  - Lexicographic systems with eight or more unknowns can now start from
    a graded basis, as systems with four to seven unknowns already did.
    The eligibility conditions are unchanged: multiaffine or with pure
    powers.
- **Non-real roots of degree 24 or more.** Aberth approximations are
  computed in doubles, then refined with exact Newton ratios and dyadic
  polishing. They are certified by disjoint Gerschgorin discs of the
  Weierstrass corrections, computed exactly in Gaussian integers. The
  quadtree search remains the fallback when the discs do not separate.
- **Shared lifting arithmetic.** Both modular order conversions now use
  one module for word-prime fields, bounded rational reconstruction, and
  the Garner step. Garner residues and the shape-position images reduce
  by a precomputed reciprocal instead of 128-bit division. This change
  alone took the reduction out of the profile's top entries.

## Method

- **Engine calls.** Each Verin cell is the median of six cold release
  calls per build. Each call runs in a fresh process with the result
  cache off and the default two-thread budget. The builds alternate as
  A B, then B A.
- **Machine load.** The machine was shared, with a load average of about
  5. Wall times describe this pairing only; retired instructions, with
  the measurement floor subtracted, are the stable metric.
- **Cap.** Every call was capped at 5 seconds, process included. A
  capped cell is not a measurement.
- **Results.** Control and candidate returned identical results on every
  input that both completed.
- **Mathematica.** Mathematica 15.0.0 references are stored numbers, not
  reruns. They come from [the stored sweeps](../../benchmarks/mathematica/sweeps.json)
  and the earlier reports cited in each table.
- **Slopes.** Least-squares log–log fits over the listed sizes. They
  summarize those sizes, not asymptotic complexity.

The inputs are the benchmark ladders: Katsura-n has n + 1 unknowns, and
cyclic-n has n. In the Python API the cases are `system.solve(*unknowns)`
and `groebner_basis(polynomials, variables, order="lexicographic")`.

## Katsura solve

| Size | Control wall | Candidate wall | Control instructions | Candidate instructions | Mathematica wall / instructions |
| --- | ---: | ---: | ---: | ---: | ---: |
| 3 | 1.04 ms | 1.04 ms | 11.81 M | 11.84 M | 5.39 ms / 70.0 M |
| 4 | 14.3 ms | 14.3 ms | 207.9 M | 208.5 M | 23.5 ms / 330 M |
| 5 | 3.57 s | **32.1 ms** | 45.52 B | **388.6 M** | 0.408 s, result check inconclusive |
| 6 | > 5 s (capped) | **188 ms** | — | **2.660 B** | > cap (process cap reached) |
| 7 | > 5 s (capped) | > 5 s (capped) | — | — | — |

The Mathematica rows for sizes 3 and 4 come from
[the primitive lex output report](2026-12-20-primitive-lex-output.md).
A later checked size-4 reference was 77.4 ms / 454 M
([exact lifting](2026-12-21-exact-lifting-and-bases.md)). Size 5 is
[0.408 s with an inconclusive check](2026-12-21-limits-bases-solving-scaling.md),
and size 6 reached Mathematica's process cap. The control's size-6 solve
took 224 s in an earlier uncapped run, which was not repeated here.

- **Size 5** is 111× faster and retires 117× fewer instructions. Its
  elimination polynomial has degree 32. Before this branch, isolating its
  non-real roots took almost the whole call.
- **Size 6** is now well under Mathematica's last observed time at size 5.
- **Slopes:**

| Fit | Wall slope | Instruction slope |
| --- | ---: | ---: |
| Candidate, sizes 3–5 | 6.83 | 6.98 |
| Candidate, sizes 4–6 | 6.25 | 6.15 |
| Control, sizes 3–5 | 15.62 | 15.87 |
| Mathematica, sizes 3–5 (size 5 unchecked) | 8.31 | — |
| Mathematica, sizes 3–4 (two points) | — | 5.40 |

  The candidate's wall slope is below Mathematica's over the same sizes.
  The Mathematica instruction slope rests on two points, so it is not
  comparable.
- **Size 7** is still over the cap. It needs the lexicographic basis of
  a 128-dimensional quotient; see below.

## Lexicographic Katsura

| Size | Control wall | Candidate wall | Control instructions | Candidate instructions | Mathematica wall / instructions |
| --- | ---: | ---: | ---: | ---: | ---: |
| 4 | 1.19 ms | 1.18 ms | 14.45 M | 14.55 M | 11.76 ms / 134.9 M |
| 5 | 11.5 ms | 11.5 ms | 150.6 M | 151.0 M | 113.0 ms / 1.262 B |
| 6 | 100 ms | 96.5 ms | 1.498 B | 1.503 B | 1.182 s / 14.695 B |
| 7 | > 5 s (capped) | > 5 s (capped) | — | — | — |

The Mathematica references are the final capped comparison in the
[order conversion report](2026-12-21-lexicographic-order-conversion.md).

- **Slopes, sizes 4–6:**

| Build | Wall slope | Instruction slope |
| --- | ---: | ---: |
| Candidate | 10.84 | 11.41 |
| Control | 10.91 | 11.42 |
| Mathematica | 11.33 | 11.51 |

- **Sizes 4–6 are unchanged.** Their quotients (16, 32, 64) stay on the
  exact path, including the sparse-Krylov rule that keeps small inputs
  off the modular route.
- **Size 7 has no comparison point.** An earlier uncapped run of the
  candidate took 92 s; there is no stored Mathematica point. A 5-second
  profile shows where the time goes: the shape-position route is taken,
  and the Garner lift and the prime images take nearly all of it. The
  basis coefficients grow about 4.7× in length from size 5 to size 6
  (428 to 2,018 digits). At size 7 the rational lift therefore needs
  thousands of 31-bit primes.
- **Next step for size 7.** The derivative-weighted coordinates and
  balanced 61-bit lift from the 32–64 range would shrink both the
  coefficients and the prime count. This route does not use them yet.

## Cyclic

| Case | Control wall | Candidate wall | Control instructions | Candidate instructions | Mathematica wall / instructions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Lex 4 | 0.13 ms | 0.13 ms | 1.150 M | 1.180 M | — |
| Lex 5 | 2.15 ms | 2.13 ms | 27.66 M | 27.69 M | 0.109 s / 381 M |
| Lex 6 | 189 ms | 186 ms | 2.549 B | 2.555 B | 1.704 s / 7.444 B |
| Solve 4 | 0.21 ms | 0.21 ms | 1.809 M | 1.832 M | — |
| Solve 5 | > 5 s (capped) | > 5 s (capped) | — | — | — |

- **This branch does not change the cyclic path.** Cyclic systems are
  multiaffine and stay within the exact conversion limit.
- **Cyclic lex is still ahead of Mathematica but scales worse.** The
  5–6 slope is 24.5 for wall time and 24.8 for instructions, against
  Mathematica's 15.1 and 16.3. Verin remains 9.2× faster at size 6, but
  this is a slope loss, and the change of order is where it would have
  to be closed.
- **Cyclic 5 solve misses the cap on both builds.** A 5-second profile
  puts 88% of the call in composing minimal polynomials for the
  algebraic fibres, through bounded annihilators in rational quotient
  arithmetic, not in the Gröbner basis (11%).

## Lexicographic systems with eight or more unknowns

SymPy's 12-vertex graph-coloring benchmarks are lexicographic, with pure
cubic powers, so they now qualify for the graded route. The candidate
returned the same bases at the same cost. With 23 edges it retired
31.18 M instructions in the control and 31.17 M in the candidate. With
24 edges it retired 30.39 M and 30.35 M. Both took 2.5 ms.

## Small inputs

- **Instruction deltas.** On calls of 1–30 M instructions, candidate
  minus control is +0.1% to +2.6%. The largest are cyclic lex 4 (+2.6%)
  and cyclic solve 4 (+1.3%), from 20 interleaved pairs each. Their
  ranges overlap: cyclic lex 4 ran 1.133–1.183 M in the control and
  1.161–1.227 M in the candidate.
- **Where the deltas come from.** Neither input reaches changed code: it
  takes direct Buchberger. Profiles differ in parsing and allocation
  growth outside the Gröbner basis, which is consistent with code
  placement rather than added work.
- **Inlining fix.** One placement effect was fixed directly: new callers
  had moved `Sparse::push` out of the reduction loops, and it is now
  marked inline.
- **Regular-tier test flag.** The graded certificate test
  `nonradical_basis_is_invariant_under_redundant_generators` had been
  flagged at +12.8% instructions.
  - **Measurement.** The development test binaries of the control and of
    the branch were run directly, interleaved, twelve times each: 6.37 M
    against 7.10 M instructions, with identical allocations (2,168) and
    peak heap (32,696 B).
  - **Cause.** Development builds share generic instances across crates.
    The new shape-basis check exported `Iterator::sum::<u32>` from the
    engine, so the test's own term ordering stopped inlining its sum.
  - **Fix.** The check now folds instead. Eight more interleaved pairs
    gave 6.37 M against 6.34 M.
