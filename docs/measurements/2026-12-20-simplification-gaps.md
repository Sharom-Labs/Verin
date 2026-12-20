# Simplification gaps against Mathematica 15.0.0

The 36 workloads in `benchmarks/mathematica/simplify.json` use stored
SymPy 1.14.0 references; the measurement does not run SymPy. The release
sweep at `b9fe0abc` completed all 72 pairings: passes versus `Simplify`,
and search versus `FullSimplify` (1 second on each search side). Each
pairing alternated sides over three rounds of nine timed samples. Values
were checked against the stored reference, with source-domain probes
substituted before Wolfram evaluation. Sizes are Wolfram `LeafCount`s
of the value; guards are audited separately, not counted as leaves.

All 72 value comparisons passed, with no mismatches at the tested
source-domain points. The initial `lost-domain` results for
`tangent-cosine` and `cotangent-power` were artifacts of Wolfram
simplifying the source *before* substituting its pole. Mathematica
fills those sampled holes; Verin correctly retains the conditions.
The `rational-surd-square` source now has its original rational constant
outside the division, as in the stored reference's source test.

The first method improvements used existing selections. `logs` folds
principal arccosine definitions (26 to 8 leaves for `closed-log-power`);
`trig.matching` contracts tangent squares (11 to 1 leaf for
`secant-minus-tangent`, with the cosine pole preserved; 6 to 4 for
`tangent-square`); and `radicals.denest` checks the positive square in
`rational-surd-square` (31 to 17 leaves). `FullSimplify` produced the
same value sizes on all four. `Simplify` produced 26, 1, 4, and 29 leaves
respectively.

## Remaining value-size gaps

| Workload | Pairing | Verin | Mathematica | Gap |
|---|---|---:|---:|---:|
| tanh-addition-residual | both | 18 | 9 | +9 |
| gamma-recurrence | search | 9 | 1 | +8; fills a sampled hole |
| log-positive-scaling | both | 9 | 2 | +7 |
| cosh-angle-difference | both | 13 | 6 | +7 |
| gamma-factorial | search | 9 | 3 | +6; fills a sampled hole |
| positive-triquadratic | both | 27 | 21 | +6 |
| sinh-angle-sum | both | 11 | 6 | +5 |
| factorial-over-x | search | 6 | 2 | +4 |
| exponential-sum | both | 11 | 9 | +2 |

## Remaining clock gaps

Only stable, value-checked pairings with no sampled domain difference
and no larger Verin value qualify. These are search/`FullSimplify` medians
in milliseconds; the first two Verin searches hit the 1-second budget.

| Workload | Verin | Mathematica | Difference |
|---|---:|---:|---:|
| sine-angle-sum | 1000.05 | 4.34 | +995.72 |
| sine-angle-difference | 1000.06 | 5.84 | +994.23 |
| cosine-angle-sum | 240.56 | 4.14 | +236.43 |
| log-pythagoras | 5.76 | 0.48 | +5.28 |
