# Balanced residues for the packed GCD image

The packed integer GCD retains the same degree-preserving prime and
exact cofactor checks. Its modular Euclidean loop now keeps residues
in `[-4095, 4095]`, rather than `[0, 8190]`. A fused update adds at
most two products and a residue; arithmetic right shift extracts its
signed upper bits in `[-4095, 4094]`. Because `2^13` is one modulo
8191, the sum of the low bits and those signed upper bits needs only
one conditional subtraction to return to the balanced interval. Both
row products and that sum fit in signed 32-bit lanes. The modular
inverse still receives canonical residues. The exact divisibility
checks and fallback to the existing multi-prime algorithm are unchanged.

## Five-second GCD sweep

The control is the previously measured crossover build (`efb5105c`);
the new build is based on `f7e1d957`. Each pair alternates execution
order and uses fresh release processes at benchmark priority, with no
warm-up and the result cache off. Each process has a five-second
watchdog. The table uses medians over completed pairs; a capped process
is not a measured GCD time.

| Size | Completed pairs | Control → balanced (M instructions) | Control → balanced (ms) |
|---:|---:|---:|---:|
| 1,600 | 5 | 37.8 → 36.6 | 15.6 → 13.7 |
| 6,400 | 5 | 319.8 → 307.8 | 142.6 → 130.6 |
| 9,600 | 5 | 611.5 → 576.9 | 277.0 → 244.3 |
| 11,200 | 5 | 793.1 → 750.2 | 205.3 → 238.2 |
| 12,800 | 5 | 995.6 → 935.5 | 249.0 → 252.6 |
| 13,200 | 5 | 1,096.2 → 1,031.3 | 314.8 → 277.7 |
| 13,600 | 5 | 1,103.1 → 1,041.3 | 312.0 → 383.9 |
| 16,000 | 4 | 1,166.4 → 1,168.0 | 308.3 → 325.5 |
| 24,300 | 5 | 1,749.1 → 1,752.1 | 656.5 → 652.2 |

The packed rungs retired fewer instructions. In particular, size 9,600
fell by 5.7%. The two transform controls' counts were within 0.2%;
their dispatch did not change. Wall samples are mixed, so the table does
not establish a wall-time improvement across the packed range. The
9,600 build-to-build wall median improved but does not establish parity
with Mathematica.

A separate capped run compared each complete printed divisor at all
nine rungs, including the timed-out control rung. In the polynomial API,
six degree pairs between 6,400 and 13,600 returned identical divisors
and both cofactors, also equal to independently planted polynomials.
At 9,600 the isolated count fell from 489M to 455M instructions.
