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

## Third batch: Gamma recurrence, positive surd products, and shifted exponentials

The sweep at `b5a5ef4d` checked all 72 pairings equal in value. Both Verin
strategies reduce `gamma-recurrence` from 9 leaves to 1, retaining the
condition that the argument is not a nonpositive integer. Mathematica's
`FullSimplify` also returns one leaf, but fills the sampled poles at zero
and −1. The new rule keeps the poles even when the argument need not be real.
The positive multiquadratic workload drops from 27 to 21 leaves, matching
both Mathematica strategies. Its radicand has a binomial factor: the rule
pairs positive rational surds in a common ratio, and the checker independently
distributes the proposed factors. It leaves the principal square root intact.

### Remaining value-size differences

| Workload | Pairing | Verin | Mathematica | Difference |
|---|---|---:|---:|---|
| gamma-factorial | search | 9 | 3 | +6 leaves; fills a sampled hole |
| factorial-over-x | search | 6 | 2 | +4 leaves; unrestricted factorial argument |
| exponential-sum | both | 11 | 9 | +2 leaves; tied Verin operation count |

The exact factorial contractions require a proved natural argument. The two
stored factorial workloads have unrestricted symbols; treating them as
Gamma extensions would change Verin's exact-factorial contract. On declared
naturals the contractions work and retain the pole at zero. The exponential
factorization is available through the existing `powers.combine` method.
Both forms of the closed benchmark cost three operations under the default
measure, so it stays unchanged. With an `exp` weight of 2 the method chooses
`exp(-3/2)*(1+E)`. The default strict-decrease policy is unchanged.

## Remaining wall-time gaps

Only stable, value-checked pairings with no sampled domain difference and no
larger Verin value qualify. These are medians of three alternating rounds of
nine samples, in milliseconds. The clock results rank the checked gaps;
they are not a controlled before/after timing comparison.

| Workload | Search | FullSimplify | Difference | Verin passes |
|---|---:|---:|---:|---:|
| sine-angle-sum | 795.99 | 4.76 | +791.22 | 0.066 |
| sine-angle-difference | 664.61 | 4.19 | +660.42 | 0.087 |
| cosine-angle-sum | 167.83 | 4.12 | +163.71 | 0.059 |
| log-pythagoras | 5.11 | 0.48 | +4.63 | 0.031 |

On all four rows the passes and search answers have the same value size.
The first three long searches retire about 10.5, 9.5 and 2.5 billion
instructions per call, respectively. The next performance target is search
work after an already compact circular contraction, not the passes rewrite.
