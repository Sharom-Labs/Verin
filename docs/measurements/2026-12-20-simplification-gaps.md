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

## Second batch: hyperbolic addition and logarithm differences

A repeat with the same settings checked all 72 pairings equal in value.
Both Verin strategies now match both Mathematica value sizes on four more
workloads:

| Workload | Before | After | Mathematica |
|---|---:|---:|---:|
| tanh-addition-residual | 18 | 9 | 9 |
| log-positive-scaling | 9 | 2 | 2 |
| cosh-angle-difference | 13 | 6 | 6 |
| sinh-angle-sum | 11 | 6 | 6 |

The existing `trig` method uses midpoint-and-offset coordinates for hyperbolic
sums and differences, and collects tangent additions in two product terms.
The Euler checker verifies the value and both domain inclusions by exact
polynomial division. It tries low powers before the degree-based witness
bound; this avoids huge intermediate polynomials without weakening the check.
For `tanh-addition-residual`, Verin retains all three cosine-hyperbolic pole
conditions, while Mathematica fills sampled constituent poles. The fixture
states the source conditions explicitly: even held substitution can mask an
undefined subexpression if Wolfram takes its reciprocal during evaluation.
The existing `logs` method combines opposite coefficients across a known
positive real divisor without assuming the other argument is real.

## Remaining value-size gaps

| Workload | Pairing | Verin | Mathematica | Gap |
|---|---|---:|---:|---:|
| gamma-recurrence | search | 9 | 1 | +8; fills a sampled hole |
| gamma-factorial | search | 9 | 3 | +6; fills a sampled hole |
| positive-triquadratic | both | 27 | 21 | +6 |
| factorial-over-x | search | 6 | 2 | +4 |
| exponential-sum | both | 11 | 9 | +2 |

## Remaining clock gaps

Only stable, value-checked pairings with no sampled domain difference
and no larger Verin value qualify. These are search/`FullSimplify` medians
in milliseconds from the second sweep. These are rankings, not a controlled
before/after timing comparison.

| Workload | Verin | Mathematica | Difference |
|---|---:|---:|---:|
| sine-angle-sum | 727.73 | 4.21 | +723.52 |
| sine-angle-difference | 651.65 | 4.18 | +647.47 |
| cosine-angle-sum | 173.23 | 4.12 | +169.11 |
| log-pythagoras | 5.74 | 0.48 | +5.26 |
