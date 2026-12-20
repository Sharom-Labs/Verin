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

The existing `powers.combine` method can factor shifted exponential sums.
The two forms of the closed benchmark were tied when exponentials counted
as one operation each.

## Fourth batch: fewer exponential evaluations

The default cost now charges two units for an exponential. This lets
simplification replace an exponential evaluation with arithmetic when the
unweighted count ties, without changing the strict-decrease rule. The
existing checked rule reduces `exponential-sum` from 11 to 9 leaves in
both strategies, matching both Mathematica results. Setting the `exp`
weight back to one retains the original form.

The release sweep at `4126d715` checked all 72 pairings equal in value.
These are the only remaining larger answers:

| Workload | Pairing | Verin | Mathematica | Difference |
|---|---|---:|---:|---|
| gamma-factorial | search | 9 | 3 | +6 leaves; Mathematica fills a sampled hole |
| factorial-over-x | search | 6 | 2 | +4 leaves; unrestricted factorial argument |

The exact factorial contractions require a proved natural argument. The two
stored factorial workloads have unrestricted symbols; treating them as
Gamma extensions would change Verin's exact-factorial contract. On declared
naturals the contractions work and retain the pole at zero.

### Remaining wall-time gaps

Only stable, value-checked pairings with no sampled domain difference and no
larger Verin value qualify. These are medians of three alternating rounds of
nine samples, in milliseconds. The clock results rank the checked gaps;
they are not a controlled before/after timing comparison.

| Workload | Search | FullSimplify | Difference | Verin passes |
|---|---:|---:|---:|---:|
| sine-angle-sum | 705.74 | 3.99 | +701.75 | 0.064 |
| sine-angle-difference | 647.86 | 4.36 | +643.50 | 0.074 |
| cosine-angle-sum | 166.69 | 4.13 | +162.56 | 0.058 |
| log-pythagoras | 5.02 | 0.48 | +4.54 | 0.033 |

On all four rows the passes and search answers have the same value size.

## Fifth batch: search work after contraction

On the largest loss, profiling put most of the search time in independent
whole-expression checks of candidates too large to win. Search now checks
whole-expression equality only for potential winners; checked local moves
still supply alternatives, including ones that initially grow the expression.
Each congruence round freezes its alternatives before rebuilding parents. One
rebuilt form per node can still travel immediately through enclosing calls;
other forms do not generate combinations until the next round. After native
angle rules stall, the overlapping external pack gets a fallback round on the
existing graph, not another native scan or a fresh progress window. No rewrite,
checker, or cost weight changed.

Paired release comparison: A is `7316345d` (the baseline binary built at
`4126d715` has identical engine sources); B is `224b7221`. Mathematica 15.0.0
ran `FullSimplify`. Each workload used all six orders of the three arms, with
five samples per arm per order and a two-second search budget. The extra
second keeps the slower baseline from hitting the limit. The table reports
medians in milliseconds and millions of retired instructions.

| Workload | A ms | B ms | Mathematica ms | A M instr. | B M instr. | Mathematica M instr. |
|---|---:|---:|---:|---:|---:|---:|
| sine-angle-sum | 709.616 | 0.390 | 4.097 | 10,470.06 | 5.39 | 47.89 |
| sine-angle-difference | 635.630 | 0.523 | 4.247 | 9,474.88 | 7.29 | 48.60 |
| cosine-angle-sum | 154.800 | 0.338 | 3.972 | 2,491.31 | 4.89 | 45.44 |
| log-pythagoras | 4.916 | 0.279 | 0.494 | 65.63 | 3.66 | 5.08 |

A and B produced the same complete results and conditions on all four
workloads. The follow-up 72-pairing corpus sweep at the original one-second
budget also checked every value against the stored references, with
unchanged result sizes and domain probes. No eligible positive wall-time
gap remained in that sweep.
