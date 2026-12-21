# Wider refinement steps for dense inverse arguments

A 30,000-digit complex arcsine profile put most of the sampled time in
sine/cosine and exponential evaluations used to refine its real and
imaginary parts. The dense logarithm at 5,000 digits also had the largest
remaining clear GMP instruction gap after the algebraic arctangent fix.
Keeping two more terms of each correction makes the error fifth-order
instead of cubic. The wider lifts reduce the precision of intermediate
iterations. The extra products use the small residual, not the full
argument.

Paired release runs, one worker and cache off, seven measured calls per
A/B/B/A leg after warm-up. Control includes the
[short-ratio series change](2026-12-20-wide-short-ratios.md). The optional
backend is shared GMP 6.3.0. Mathematica values are stored Wolfram Engine
15.0.0 medians for the same workloads. Counts are millions of retired
instructions; printing and verification were untimed.

| Workload | Rust before → after | GMP before → after | Mathematica | Rust / Mathematica | GMP / Mathematica |
|---|---:|---:|---:|---:|---:|
| Complex arcsine, 30,000 digits | 3,020.30 → 2,731.68 | 944.50 → 824.76 | 1,071.26 | 2.55× | 0.77× |
| Algebraic log, 5,000 digits | 45.68 → 42.29 | 34.94 → 31.46 | 31.24 | 1.35× | 1.01× |
| Algebraic log, 30,000 digits | 881.86 → 800.11 | 329.84 → 284.23 | 531.32 | 1.51× | 0.53× |
| Complex power, 30,000 digits | 3,244.14 → 3,238.76 | 1,072.36 → 1,070.75 | 1,250.46 | 2.59× | 0.86× |

The first three rows improved by more than both 2% and the instruction
spread on each backend; complex power was unchanged at that tolerance.
With the default backend, power and arcsine still have the largest
absolute instruction gaps among these workloads. With GMP, the residual
5,000-digit algebraic log gap is smaller than the measurement tolerance.

Both builds returned identical exact endpoints on all 56 numeric cases,
including the new refinements. Each enclosure retained the requested width
and contained the refined reference. Independent wide series checks for
arctangent and logarithm passed as well.
