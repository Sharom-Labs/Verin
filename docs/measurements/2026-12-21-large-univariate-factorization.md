# Larger dense univariate factorization

This extends the [first dense-factorization pass](2026-12-20-univariate-factor-scaling.md)
using the same registered `factor_univariate` inputs, a product of three
dense integer polynomials of degrees `n`, `n`, and `floor(n/2)`. The stored
Mathematica 15.0.0 anchor is size 900 (input degree 2,250), at 0.986 s.
The 720 rung is input degree 1,800 and includes a linear factor.

## What changed

- Solve the top of eight existing Berlekamp pivots as a small triangular
  system. Apply the eight row updates to the lower coefficients in one
  pass with delayed modular reduction. Preserve each individual multiplier
  for reconstruction; missing pivots use the previous pair/single updates.
- Pair the smallest-degree modular factors first when building larger
  Hensel trees. This keeps expensive high-degree leaves near the root.
  Cache subtree products and write lifted factors back in the original
  order so recombination masks keep their meaning.
- A profile at 900 exposed a regression after the introduction of dense
  half-GCD: repeated modular GCDs in the Berlekamp split were paying for
  matrix construction at a size where word Euclid was faster. Keep the
  delayed word path in its established safe size range when the modulus
  fits the small inverse table. Larger problems and moduli retain the
  half-GCD dispatch.
- After an exact division, reuse the parent log-derivative filter's
  complete list of candidate masks. If neither a listed subset nor its
  complement is strictly inside one child, that child cannot split. If a
  possible split remains, recurse as before.

## Checked results

These are medians of three cold release calls per Verin build and size,
interleaved against an unchanged factoring control. The process deadline
of 10 s includes parsing and printing; the table times the operation only.
Every result multiplied back coefficient by coefficient and matched the
stored independent factor degrees and multiplicities. The Mathematica
measurements are reused from the [checked calibration](algebra-near-second.md),
not taken from the initial 480 anchor with unusual wall timing.

| Size | Control Verin (s) | New Verin (s) | Stored Mathematica (s) | Control / new / Mathematica instructions (billions) |
| ---: | ---: | ---: | ---: | ---: |
| 320 | 0.0983 | 0.0831 | 0.157 | 1.270 / 0.985 / 1.937 |
| 480 | 0.395 | 0.282 | 0.253 | 4.196 / 3.115 / 2.881 |
| 720 | 1.514 | 1.059 | 0.463 | 15.668 / 11.124 / 6.584 |
| 900 | 3.217 | 1.408 | 0.986 | 34.801 / 16.156 / 12.908 |

At 720 the new path uses 29% fewer instructions; at the 900 anchor it
uses 54% fewer. The latter also beats the 20.17-billion-instruction
result from before the half-GCD regression. The timed samples at 900
were noisy (1.16–2.66 s for the new build), whereas the new instruction
counts varied by less than 0.2%. Both large sizes still trail Mathematica
in this run. In particular, the measured wall-time gap is wider at 720,
even though the absolute time saved is greater at 900.

Local log-log fits from the three largest checked paired sizes (480,
720, 900) do not predict asymptotic complexity:

| Metric | Control Verin | New Verin | Stored Mathematica |
| --- | ---: | ---: | ---: |
| Wall time | 3.33 | 2.64 | 2.08 |
| Retired instructions | 3.35 | 2.68 | 2.34 |

## Reproduction

Generate the registered cases with `factor_univariate` in
`just/mathematica_sweeps.py`. Run the release `sweep` executable with
`repeats=1`, `warm_up=false`, and `VERIN_CACHE=off`, using one fresh process
per sample and retaining only checked points for the fit. The shared
wrapper can collect a separate fresh reference:

```sh
just bench-mathematica sweeps --limit 10 --verin-timeout 10 --stop 10 \
    --point factor_univariate:320 --point factor_univariate:480 \
    --point factor_univariate:720 --point factor_univariate:900 \
    --store target/large-univariate-factorization.json
```
