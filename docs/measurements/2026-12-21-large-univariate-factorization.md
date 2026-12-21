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
- In a Berlekamp separator pass, skip factors already assigned a residue.
  After checking all but one value, every remaining component must have
  that last value, so it cannot yield another split in that pass.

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
| 320 | 0.106 | 0.0691 | 0.157 | 1.270 / 0.897 / 1.937 |
| 480 | 0.345 | 0.277 | 0.253 | 4.194 / 2.913 / 2.881 |
| 720 | 1.259 | 0.916 | 0.463 | 15.661 / 10.548 / 6.584 |
| 900 | 2.853 | 1.174 | 0.986 | 34.772 / 14.975 / 12.908 |

At 720 the new path uses 33% fewer instructions; at the 900 anchor it
uses 57% fewer. The latter also beats the 20.17-billion-instruction
result from before the half-GCD regression. The intermediate build still
checking all separator values took 1.468 s and 16.161 billion instructions
at 900 in the same round. The final 900 samples range from 1.142 to 1.246 s;
the instruction spread is below 0.1%. Both large sizes still trail
Mathematica. The wall-time gap is wider at 720, even though the absolute
time saved is greater at 900.

Local log-log fits from the three largest checked paired sizes (480,
720, 900) do not predict asymptotic complexity:

| Metric | Control Verin | New Verin | Stored Mathematica |
| --- | ---: | ---: | ---: |
| Wall time | 3.34 | 2.38 | 2.08 |
| Retired instructions | 3.35 | 2.67 | 2.34 |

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

## Closing the remaining near-second gap

Cold profiles of the previous build put most of the 900 case in
Berlekamp elimination and separator GCDs. At 720, the expensive fallback
was a 66-bit Hensel lift to construct the logarithmic-derivative subset
filter, after the short lift had already produced enough digits to
reconstruct an exact divisor. No change was made to the benchmark
polynomials or to the factorization contract.

- At low precision, meet-in-the-middle products of the modular leaves'
  constants find subsets consistent with a divisor of the scaled input
  constant. This is a bounded reconstruction probe, not an exclusion
  proof. A candidate must divide the input exactly. The existing
  certified higher-precision fallback remains available.
- A successful early probe saves full-degree modular screens. Descendants
  inherit any existing good images: restricting the modular leaves to
  an exact child uses division, not another modular factorization. They
  can request further screens before constructing higher-precision lifts.
- Wide word-size lifts multiply their coefficients by tightly packed
  exact convolution; digit corrections and small-prime Euclidean GCDs
  use narrow delayed accumulators under explicit size bounds.

Three interleaved cold samples per build and size checked the exact
coefficient product and the stored independent degrees and
multiplicities. Operation time excludes parsing and printing. Mathematica
15.0.0 values are the same stored checked pairs as above; no Mathematica
factorization was rerun.

| Size | Control Verin (s) | New Verin (s) | Stored Mathematica (s) | Control / new / Mathematica instructions (billions) |
| ---: | ---: | ---: | ---: | ---: |
| 320 | 0.072 | 0.026 | 0.157 | 0.897 / 0.331 / 1.937 |
| 480 | 0.224 | 0.092 | 0.253 | 2.911 / 1.205 / 2.881 |
| 720 | 0.850 | 0.234 | 0.463 | 10.565 / 2.974 / 6.584 |
| 900 | 1.401 | 0.682 | 0.986 | 15.005 / 7.720 / 12.908 |

The new build beats both stored large timings and instruction counts.
The local wall/instruction slopes at 480, 720, and 900 are 3.08/2.87
(control 2.96/2.68, Mathematica 2.08/2.34). Absolute times are lower at
all four checked sizes, but these data do not show a better slope.
