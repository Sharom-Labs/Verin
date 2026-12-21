# Packed columns for exact graded basis reduction

The [exact lifting and basis measurements](2026-12-21-exact-lifting-and-bases.md)
left cyclic 6 and Katsura 8 slower than the stored Mathematica clocks at
background priority, although both beat those clocks at normal priority.
Here the objective is to reduce the work done on the exact graded path.

## Where the work went

The integer route for these inputs is fraction-free Buchberger with
Gebauer–Möller criteria, not F4. It does not build or factor an F4 matrix.
The closest linear-algebra operation is cancellation of a column by a
shifted sparse divisor row, with periodic exact division by the row's
content. A separate instrumented release build recorded these phases:

| Workload | Pair selection | S-polynomials | All reduction | Row merges | Content and normalization |
| --- | ---: | ---: | ---: | ---: | ---: |
| Cyclic 6, both attempts | 0.25 ms | 2.16 ms | 86.04 ms | 49.43 ms | 70.28 ms |
| Katsura 8 | 2.03 ms | 27.67 ms | 8,739.74 ms | 5,725.63 ms | 2,298.73 ms |

The clocks are nested, not additive. Cyclic 6's degree-first probe hit
the coefficient-growth limit and restarted with sugar-first ordering;
in the second attempt 98.77 ms was spent refreshing tails, including
its own reductions and normalizations. Katsura 8 completed on the first
attempt and made 525,337 row merges. Pair selection was not the bottleneck
on either case. The instrumented clocks locate the work; the uninstrumented
pairs below quantify the change.

## Change

For wide integer graded reverse lexicographic reductions, store each
column in one word when its total degree and complemented exponents fit.
The order of those words is the monomial order. A monomial shift adds one
word: even the largest shifted degree is bounded by the cancelled term's
degree, so no field carries into its neighbor. Merge steps compare the
words directly and copy runs of columns together. A reducer packs each
selected divisor only on first use and decodes surviving terms at the
end. The arithmetic, divisor choices, growth check and content cadence
are unchanged. Narrow rows, larger degrees, other orders, and reductions
carrying quotient or cofactor witnesses retain the general path.

In three alternating raw-polynomial pairs, cyclic 6 fell from 1,604.5 M
to 1,540.1 M retired instructions, and Katsura 8 from 87,970.3 M to
72,084.1 M. Every pair returned the same entire basis. An alternate
merge search that handled very short runs separately did more work on
Katsura 8. Starting normalization from a common divisor of sampled
coefficients, then proving exactness across the row, did not improve the
cyclic control. Fusing small coefficient products and sums saved another
2.1% on the raw cyclic case but only 0.1% on Katsura 8; it was not
retained in the column representation change.

## Paired results

Three alternating single-worker release pairs at normal priority, with
cold result caches. Instructions subtract the counter read floor; printing
and checks are outside the operation clock. The control is `3e861087` and
the candidate is `10cce5a7`. Mathematica 15.0.0 values are the same stored
observations used in the previous comparison, not simultaneous runs.

| Case | Verin wall seconds, control → candidate | Verin instructions (millions), control → candidate | Stored Mathematica seconds / instructions (millions) |
| --- | ---: | ---: | ---: |
| Cyclic 4, graded | 0.000266 → 0.000311 | 1.020 → 1.065 | — |
| Cyclic 5, graded | 0.001836 → 0.001998 | 16.21 → 16.33 | — |
| Cyclic 6, graded | 0.1112 → 0.1095 | 1,638 → 1,548 | 0.139 / 2,224 |
| Katsura 4, graded | 0.000680 → 0.000678 | 7.61 → 7.67 | — |
| Katsura 6, graded | 0.0675 → 0.0573 | 936.5 → 769.0 | — |
| Katsura 7, graded | 0.599 → 0.518 | 8,718 → 7,065 | — |
| Katsura 8, graded | 6.293 → 5.337 | 88,175 → 72,281 | 20.76 / 203,623 |
| Cyclic 6, lex | 0.2994 → 0.2768 | 3,922 → 3,839 | 1.704 / 7,444 |

Cyclic 6 and Katsura 8 retired 5.5% and 18.0% fewer instructions in
these end-to-end operation pairs. All three normal-priority candidate
samples for each were below its stored clock. The small cold calls are
more sensitive to fixed process costs and scheduling (one cyclic 4 call
took 31.6 ms).

Two pairs at background priority, with the same controls and exact
answer checks:

| Case | Verin wall seconds, control → candidate | Verin instructions (millions), control → candidate |
| --- | ---: | ---: |
| Cyclic 6, graded | 0.582 → 0.581 | 1,637 → 1,553 |
| Katsura 8, graded | 34.64 → 27.02 | 88,375 → 72,394 |

The instruction savings persist at background priority. Katsura 8 also
has a lower wall median, but neither background median beats its stored
Mathematica wall reference. The normal-priority results do not establish
a scheduling-independent wall-time win.

Five alternating warm pairs (15 measured calls per side after warm-up)
showed no comparable regression on the small controls. The largest
instruction increase was 0.11%.

| Small control | Wall microseconds, control → candidate | Instructions (millions), control → candidate |
| --- | ---: | ---: |
| Cyclic 4, graded | 50.8 → 53.8 | 0.584 → 0.578 |
| Cyclic 5, graded | 1,112.6 → 1,127.0 | 15.322 → 15.338 |
| Katsura 4, graded | 493.7 → 504.1 | 6.917 → 6.917 |
| Cyclic 5, lex | 1,963.1 → 2,013.9 | 27.036 → 26.893 |

## Answer checks

All paired outputs matched in full. Both priority runs of each target
also matched the entire exact basis from the earlier stored-answer
comparison: 20,111 bytes for cyclic 6 and 1,430,826 for Katsura 8.
The polynomial tests include an independent finite-field ideal check
for cyclic 6, as well as the cyclic and Katsura lex elimination checks.

Five alternating instruction runs covered 396 regular polynomial,
checking and solving tests. The median per-test changes were −0.16%,
+0.07% and +0.03%, respectively. All passed, as did 132 regular algebra
tests, 43 slow polynomial tests, eight slow Gröbner solving tests, scoped
all-target Clippy, 59 C tests and the compiled C end-to-end example, and
125 Python solving, algebra, and reachability tests on the rebuilt extension.

## Series scaling was already checked

The [stored series sweeps](../../benchmarks/mathematica/sweeps.json) check
all coefficients for all three families at orders 10 through 640. At the
largest common stored order the operation clocks were:

| Series, order 640 | Verin wall seconds | Mathematica wall seconds | Verin / Mathematica instructions (millions) |
| --- | ---: | ---: | ---: |
| `exp(sin(x))` | 0.0595 | 2.611 | 773 / 12,084 |
| `tan(x)` | 0.0450 | 1.941 | 536 / 13,696 |
| `log(1+x)/(1-x-x²)` | 0.0434 | 0.0923 | 524 / 1,065 |

A subsequent [full-coefficient log-quotient sweep](2026-12-20-log-quotient-recurrence.md)
covered orders 640, 960, 1280, 1600, and 1920. At order 1920 the fresh
pair took 0.288 s versus 3.673 s. No further series change was needed for
these measured scales.
