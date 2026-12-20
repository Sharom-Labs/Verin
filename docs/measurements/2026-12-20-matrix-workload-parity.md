# Exact matrix workloads against Mathematica 15

Symbolic inverse D was the largest ranked matrix wall-time deficit in the
previous workload screen: 232 µs versus Mathematica's 181 µs. The refreshed
workload screen on `47bcdbb4` reversed it: 114 µs versus 175 µs. The inverse
handoff measurements on `1f4c3c6d` confirmed the result (110 µs across six
paired Verin processes, 174 µs in the separate Mathematica reference run).
Both returned the same exact inverse. Aliases of this workload share the
same implementation and are counted once.

The refresh measured 121 distinct matrix programs; 112 had passing answer
checks, and none of those 112 had a positive median wall gap. The closest
was the 10×10 numeric row reduction at 22.5 µs versus 24 µs, within the
2 µs noise floor. All 36 checked determinant and inverse sweep sizes in the
prior screen were also at or below Mathematica by median wall time.

Nine otherwise measured programs could not be ranked because the checker
rejected their results. Linear solves compared a one-column matrix against
a flat vector. Scalar determinant, cofactor, and characteristic-polynomial
results can have different exact rational forms; normalizing their
polynomial difference proves equality. The revised checks passed for all
nine on `1f4c3c6d`, with the same Verin answers as on `47bcdbb4`.

| Previously unchecked program | Verin µs | Mathematica µs |
|---|---:|---:|
| Determinant D | 292 | 5,823 |
| Characteristic polynomial D | 447 | 6,626 |
| Cofactor D | 120 | 1,524 |
| Linear solve A / B / C / D | 27 / 29 / 14 / 123 | 128 / 123 / 50 / 3,630 |
| Generic 3×3 linear solve | 25 | 5,138 |
| Symmetric 3×3 linear solve | 25 | 3,860 |

These times are from the refresh, not the separate untimed answer checks:
three pairs of five measured samples per side on `47bcdbb4`, using
Mathematica 15.0.0. Setup and answer checking are outside the timed region.
The new checks cover exact entry equality, the determinant guard, and the
matrix equations. Controls with a wrong entry, shape, polynomial, or a
missing or wrong guard were rejected. No kernel change is indicated for
these workloads by this screen.
