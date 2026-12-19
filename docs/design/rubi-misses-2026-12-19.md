# Rubi misses by cause (2026-12-19)

Measured on main at `dbcac6fd`, using the same sample as [OSR coverage](osr.md#coverage):
every 20th Rubi test problem that converts to Verin's syntax (3,384), with
real `x` and real parameters, 2 s per problem and per method. The pinned
rules are the OSR-Lean export at `faecf07`: 4,155 integration rules, 1,859
of them proved over the reals, plus 38 real `fractional_powers/1` proofs.

`method="rubi"` completes 548 problems (547 checked; one is inconclusive)
and `auto` completes 793. Together they complete 833, leaving 2,551
problems unsolved by either method.

## Classes

Each problem that `method="rubi"` leaves incomplete gets the first class
below that applies. The match columns come from the match-only survey of
the integrand's top-level summands against all 4,155 rules (constant
factors removed). The survey matches the integrand as written: no neutral
factors, no trigonometric normalization, and no evaluation of residuals.

| Class | Problems | `auto` completes | Neither completes |
|---|---:|---:|---:|
| Rubi complete, checked | 547 | 507 | — |
| Rubi complete, checker inconclusive | 1 | 1 | — |
| Out of time (2 s) | 21 | 0 | 21 |
| A proved rule matches; no complete chain | 516 | 97 | 419 |
| Only rules without a non-integer proof match (v1 proved) | 316 | 24 | 292 |
| Only refuted rules match | 169 | 15 | 154 |
| No rule in the fork matches as written | 1,814 | 149 | 1,665 |

**Out of time.** Of the 21, 20 still run out of time with 10 s and ten
times the step budget. The other one ends without an answer.

**A proved rule matches; no complete chain.** This class is not a budget
problem. With 10 s and ten times the step and work budget (20,000 steps),
none of the 516 completes. In 483 of them the search found no chain at all
and returns the input. In 33 it returns a partial answer:
- In 11 of the 33, the only integrals left open are special-case branches
  whose integrand carries a guard, such as `∫ (A/(a x³) (a ≠ 0)) dx` in
  the case `B = A b/a ∧ b = 0` of 1.1.2.4 #65.
- The rest leave degenerate products of powers, such as
  `∫ √(b x)/x^(5/2) dx` in the case `a = 0`.

The matching proved rules are dominated by rules that are rarely the step
that closes the chain:

| Proved rule matching at the top level | Problems |
|---|---:|
| `rubi_1_1_3_2_r83_nondegenerate` (scales the coordinate; a no-op at scale 1) | 137 |
| `rubi_1_1_1_3_r26_nondegenerate` | 57 |
| `rubi_1_1_3_5_r30_nondegenerate` | 43 |
| `rubi_1_1_1_3_r28_nondegenerate` | 41 |
| `rubi_1_1_1_3_r25_nondegenerate` | 39 |
| `power_binomial_times_linear_nondegenerate` | 33 |

By section, 1.1.3.2 (86 problems) and 1.1.1.3 (82) lead, followed by
1.1.2.4 (34), 1.1.2.2 (31), and 1.2.1.2 (23).

**Only rules without a non-integer proof match.** These 316 problems
match 254 distinct rules with a v1 (integer exponent) proof that lack a
`fractional_powers/1` proof. A measurement build treated rules as having
one, without proofs, to bound what proving them could gain:

| Rules treated as extended (measurement only) | Rubi completes | Either completes |
|---|---:|---:|
| None (as pinned) | 0 | 24 |
| The 254 matching rules | 15 | 35 |
| All 1,821 v1-proved rules without one | 24 | 40 |
| The 18 `transfer` rules (linear splits) | 0 | 24 |

So even proving every such rule completes at most 24 more problems for
Rubi on this sample: after the first step, the residuals still don't
close. The same measurement on the 516 problems where a proved rule
matches gives 25 more for Rubi and 10 more for either method. Across both
classes, then, all 1,821 proofs would complete at most 49 more problems
with Rubi and 26 more with either method. The most frequent rules are the 1.2.1.3 transfers `r57` (31
problems), `r55` (20), and `r54` (10), then `rubi_5_1_6_r3` (11) and
`rubi_7_1_6_r2` (10).

**Only refuted rules match.** 148 distinct rules match. Only the top few
reach more than five problems, so corrected variants would gain little per
rule:

| Refuted rule | Problems | Only refuted match |
|---|---:|---:|
| `rubi_4_1_3_1_r43` | 10 | 5 |
| `rubi_5_3_4_r97` | 7 | 0 |
| `release4173_5_3_4_r105` | 7 | 0 |
| `rubi_4_1_1_2_r22` | 6 | 5 |
| `rubi_5_1_4_r21` | 6 | 5 |

**No rule in the fork matches as written.** These 1,814 problems split by
whether the fork has rules from the problem's own Rubi section (the
section in its file name):

| Problem's section in the fork | Problems |
|---|---:|
| Has rules proved over the reals | 1,149 |
| Has no rules at all | 597 |
| Has rules, none proved over the reals | 26 |
| Independent test suites (no Rubi section) | 42 |

The sections with no rules at all that hold the most of these problems are
4.2.4.2 (66), 4.2.2.1 (42), 6.7.1 (38), 4.2.3.1 (29), 6.1.1 (20), 1.2.1.9
(19), and 4.2.4.1 (19). Exponentials
(chapter 2) have 44 rules in the fork, 12 proved over the reals; Rubi
completes none of the 47 sampled exponential problems.

By chapter, trigonometric functions hold the most no-match problems (796),
then algebraic (454), hyperbolic (195), inverse hyperbolic (109), and
logarithms (89). Some of these do match after the search's own
normalizations, which the survey does not apply. Those problems are then
in the search's other failure modes, not counted again here.

## Follow-up: locally constant factors

Many problems in the no-match class have a non-integer power of a product,
of a power, or of a sum with a repeated factor: `(c (a + b x)³)^(1/2)`,
`(a sinh⁴ x)^(3/2)`, `(a² + 2abx + b²x²)^(5/2)`. Rubi's piecewise constant
extraction splits these; Verin now does the same
([OSR search, step 4](osr.md)). On the same sample:

| | Before | After |
|---|---:|---:|
| `method="rubi"` complete | 548 | 651 |
| `method="auto"` complete | 793 | 880 |
| Either | 833 | 920 |
| Refuted by the checker | 0 | 0 |

No problem either method completed before is lost. Products and powers
alone gave 55 more for Rubi and 53 more for either method; repeated factors
of sums gave the rest. Three problems in 1.2.1.3 (#1735, #1755, and #1775)
used to end unevaluated in a few milliseconds and now run out of time.
Their split integrands, such as `(A + B x)(a + b x)³/(d + e x)⁹`, are
rational functions with six parameters, and Verin's rational algorithm
spends the time in greatest common divisors over the parameters. The same
happens when they are written that way directly.

## Follow-up: residuals that a change of coordinates fills

Measured at `4c440976`, the same sample and limits. Other changes since the
note moved the starting point to 658 complete for Rubi, 881 for `auto`, and
927 for either. The class "a proved rule matches; no complete chain" then
held 494 problems.

**Why the matching rules led nowhere.** A trace of 60 random problems of
the class showed one cause above the rest: the chain reaches a residual
such as `∫ 1/(x (2 - 3x)^(3/4)) dx` or `∫ 1/(√x (a + b x)) dx` that no
certified rule integrates as written. Rubi reaches these through
substitution rules with local variables (`With`, such as
`x → (a + b x)^(1/q)` in 1.1.1.2), which OSR v1 cannot state; only 16
of Rubi's 1.1.1.2 rules are in the fork. Verin's algorithms integrate many
of them, but only through the changes of coordinates that `auto` tries
last (a linear fractional radical as coordinate, Euler coordinates,
affine parts, pullbacks), and residuals did not use those.

**The change.** When the whole search completes nothing, it runs again
with these changes of coordinates also filling residuals (and case
branches). Every chain found without them keeps its answer and its cost,
so no problem completed before changes. In `auto` the same search comes
after `auto`'s own changes of coordinates (or after its full-budget Rubi
retry, when that runs). The changes of coordinates are Verin's checked
algorithms; the rules' theorems hold for any antiderivative of their
residuals, so nothing about the rules' regions changes.

| | Before | After |
|---|---:|---:|
| `method="rubi"` complete | 658 | 759 |
| `method="auto"` complete | 881 | 919 |
| Either | 927 | 965 |
| Refuted by the checker | 0 | 0 |
| Rows with a method out of time (2 s) | 57 | 72 |

No problem either method completed before is lost. Of the 101 new Rubi
answers, 97 are numerically checked; the checker is inconclusive on three
(Stewart #238, 1.1.1.3 #2320 and #2500) and does not support one
(1.1.1.3 #880). These four agree with the integrand at 7 to 18 sample
points each when differentiated numerically (40 digits, the differences
below 10⁻¹² relative). The 15 more rows out of time were incomplete
before; the longer search reaches the limit instead of giving up. On the
612 problems both methods completed before, the coverage run retires the
same number of instructions (83.28 and 83.28 billion before, 83.33 and
83.24 billion after: within run-to-run variation).

By class, 81 of the new Rubi answers come from this class, 14 from "no
rule matches as written" (the search's own normalizations reach a rule),
and 6 from "only rules without a non-integer proof match". Six problems of
the class now run out of time.

**What is left of the class** (407 problems), from a trace of each. A dead
end is a subproblem where no rule applies and the algorithms find nothing;
each problem is counted by the kind of its most frequent dead end:

| Cause | Problems |
|---|---:|
| Chains end at residuals with radicals | 160 |
| The only proved match is the identity scale of 1.1.3.2 #83 (in effect no rule matches) | 75 |
| Chains end at trigonometric residuals, such as `∫ 1/(a + b sin(c + d x))` | 67 |
| Every chain loops or is cut off | 46 |
| Chains end at rational residuals with parameters, such as `∫ 1/((a + b x²)(c + d x²)²)` | 29 |
| Chains end at exponentials and logarithms, mostly non-elementary (`∫ e^(4x)/x`) | 16 |
| Chains end at symbolic powers | 14 |

The radical dead ends are mostly Rubi's 1.1.1.2 base cases:
`∫ 1/((a + b x) √(c + d x))`, `∫ 1/(√(a + b x) √(c + d x))`,
`∫ √(c + d x)/√(a + b x)`, and their numeric counterparts such as
`∫ 1/(√(1 - 2x) (2 + 3x) √(3 + 5x))`. Of the 160, 125 have symbolic
parameters. Neither method integrates these residuals today. Two pieces
would reach them: two square roots of linear functions combined into one
root of a linear fractional function (`√u √v` and `√(u/v) v` differ by a
factor that is constant wherever `u v ≠ 0`, as for the factors above), so
that the
existing linear fractional coordinate applies; and rational integrals
whose quadratic denominators need a sign case on a parameter expression
(`∫ 1/(b t² + a d - b c) dt`).

## Follow-up: radicals of linear functions and parameter cases

Measured on the same sample and limits, against main after the previous
follow-up and a change that tries bounded radical charts before Rubi in
`auto` (758 complete for Rubi, 919 for `auto`, 964 for either). Four
general changes, none specific to a problem:

1. **Charts whose determinant may vanish.** The linear fractional chart
   `t = ((a x + c)/(h x + j))^(1/n)` needs `a j − c h ≠ 0`. When that is
   undecided (`d` in `√(c + d x)`), the chart is now used where it is
   nonzero and the answer split on it, as the rational algorithm splits on
   its coefficients. Where it vanishes the radicand is a constant; that
   branch is integrated again with the radical of the constant, and its
   other radicals get the changes of coordinates too.
2. **Two radicals of linear functions merged into one.** `u^p v^r` with
   `p + r` an integer is `R (u/v)^p v^(p+r)`, and `R` is constant on every
   interval where `u v ≠ 0` (the same argument as for the locally constant
   factors above). `∫ f` is `R` times the integral with the single radical
   `(u/v)^p`, which the chart above rationalizes, guarded by `u ≠ 0` and
   `v ≠ 0`. This reaches `∫ 1/(√(a + b x) √(c + d x))`,
   `∫ √(c + d x)/√(a + b x)`, and `∫ 1/(√(1 − 2x) (2 + 3x) √(3 + 5x))`.
3. **Case splits through a symbolic coefficient.** A condition `k p + r`
   that is linear in a parameter `p` whose coefficient `k` is not a number
   is now solved: first the branch `k = 0` (with `k` solved), then
   `p = −r/k`. Before, such a condition (`a d − b c`) left the answer
   incomplete. A special integrand that divides by an identically zero
   denominator needs no branch, like a substitution that is undefined.
4. **Sign cases for the algorithms behind Rubi.** The real quadratic case
   split (`∫ 2/(b t² + a d − b c)` by the sign of the discriminant), which
   `auto` already used, now also fills Rubi's residuals and the integrals in
   a chart's coordinate, where the logarithmic algorithm's answer is
   incomplete.

In `auto`, the split charts and merged radicals come with the changes of
coordinates after Rubi's rules; before them, Rubi keeps what it reads
directly.

| | Before | After |
|---|---:|---:|
| `method="rubi"` complete | 758 | 853 |
| `method="auto"` complete | 919 | 1,028 |
| Either | 964 | 1,067 |
| Refuted by the checker | 0 | 0 |
| Rows with a method out of time (2 s) | 53 | 61 |

No problem either method completed before is lost. The checker is
inconclusive on 7 new answers (six from 1.1.1.3, #2300 to #2640, and 5.1.5
#128); differentiated numerically at 40 digits they agree with the
integrand at every sampled point (13 real points each, and 40 for #128,
the differences below 10⁻¹² relative). The 8 more rows out of time were
incomplete before. On the 713 problems both methods completed before and
after, run one at a time, the instructions retired fall from 273.5 to
245.6 billion; no problem rises by more than 5%, and 54 fall by more.

Of the 161 problems in the class "chains end at residuals with radicals",
Rubi now completes 46. Of the whole class "a proved rule matches; no
complete chain" (407), it completes 66 more, 46 of them radical and 17
rational; 29 more come from other classes.

**What is left of the radical class** (115 problems, 94 with parameters),
by the kind of their most frequent dead end in a trace taken before the
last of the changes above (which completed 12 more of the first kind):

| Dead end | Problems |
|---|---:|
| Square roots of linear functions, mostly with parameters, whose chains still end there | about 52 |
| Square roots of quadratics or higher (`x^(3/2) √(b x² + a)`), Rubi's 1.1.2 and 1.2 base cases | 30 |
| Cube and higher roots (`x^(5/3)/(b x + a)`, `∛(a + b x)/∛(c + d x)`): the chart gives a rational function whose cubic denominator has parameters | 27 |
| Symbolic exponents and proportional radicands (`√(b x + b c/d)`) | 6 |

## Follow-up: binomial denominators and partial answers

Measured on the same sample and limits, against main after the previous
follow-up. Four general changes:

1. **Binomial denominators over the parameters.** A factor `xⁿ + c`
   (`n` = 3, 4, 6, or 8) with `c` free of `x` gives residues of degree `n`
   over the parameters, which the logarithmic algorithm does not split.
   Where `c/κ > 0`, `x = ρ s` with `ρ = (c/κ)^(1/n)` makes it a multiple
   of `sⁿ + κ`, which splits over ℚ (`κ` is `±1`, `4`, `27`, or `−16`, by `n`
   and the sign of `c`); the answer is split on the sign of `c` and where `c` or the
   leading coefficient vanishes. Several binomials are first separated by
   partial fractions. A denominator over ℚ with a numerator over the
   parameters is integrated by linearity in the parameters, with no
   condition on them (see [integration](integration.md)).
2. **Rubi after a partial answer in `auto`.** Rubi's full search with the
   changes of coordinates now also runs when the remainder's changes of
   coordinates leave a partial answer, and on the whole input when the
   rational algorithm leaves a case unevaluated.
3. **Proportional radicands.** `u^p v^r` with `u = k v` is one radical of
   `v` for any exponents (`(b c + b d x)^(1/3)` and `√(c + d x)`).
4. **Binomial differentials with a fractional power of `x`** answer where
   `x > 0`, the only place the integrand is real.

| | Before | After |
|---|---:|---:|
| `method="rubi"` complete | 852 | 882 |
| `method="auto"` complete | 1,028 | 1,118 |
| Either | 1,066 | 1,124 |
| Only `method="rubi"` | 38 | 6 |
| Refuted by the checker | 0 | 0 |
| Rows with a method out of time (2 s) | 62 | 55 |

The 121 new method answers are all checked (116 numerically, 5 proved).
One Rubi row, 1.1.1.3 #1100, ran out of time in the sample run; it takes
1.6 to 1.8 s with either build and completes with both when run alone. On
the 813 problems both methods completed before, run one at a time, the
instructions retired fall from 379.3 to 378.4 billion; 10 problems fall by
more than 5% and 4 rise by more: 7.1.5 #59 (36%), 1.2.3.2 #130 (14%),
1.1.1.2 #500 (9%), and 1.1.3.2 #1769 (7%). In each, a method that failed
early on an intermediate integral now completes it, and the answer comes
through another route.

Of the 19 sample rows whose chart leaves a cubic or higher denominator with
parameters, 12 now complete. Of the rest, 1.1.3.8 #413 completes in 7.7 s,
three more of 1.1.3.8 (#173, #193, #493) run out of time, one needs
`x⁵ + a⁵` and one `x⁸ + c` with `c > 0` (real factors with `√5` or
`cos(π/8)`), and 1.1.2.4 #1105 ends elsewhere.

## Reproduction

`VERIN_RUBI_PROBLEMS` names the sample TSV (problem id, parameter names,
Verin input) and `VERIN_RUBI_CATALOGUE` the export's
`integration.osr.json`. Run the coverage and the survey as in
[the proof queue](osr-proof-queue.md#reproduction). Then classify each row
of the coverage by the rules the survey lists for it:

```python
import collections, json, sys

coverage, survey, catalogue, extensions = sys.argv[1:5]
rules = {r["id"]: r for r in json.load(open(catalogue))["rules"]}
def real(rule):
    return next(v["status"] for v in rules[rule]["verification"]
                if v.get("domain") == "real")
extended = {r["id"] for r in json.load(open(extensions))["records"]
            if any(v["domain"] == "real" for v in r["verification"])}
hits = collections.defaultdict(list)
for line in open(survey):
    if line.startswith("hit\t"):
        _, problem, rule, fractional, _ = line.rstrip("\n").split("\t")
        hits[problem].append((rule, fractional == "true"))
def kind(rule, fractional):
    if fractional and rule in extended or not fractional and real(rule) == "proved":
        return "usable"
    return "noninteger" if fractional and real(rule) == "proved" else "refuted"
counts = collections.Counter()
for line in open(coverage):
    row = line.rstrip("\n").split("\t")
    if len(row) < 9 or "#" not in row[0]:
        continue
    rubi = row[1]
    if rubi == "true":
        continue
    if rubi == "timeout" or "time_limit" in rubi:
        counts["time"] += 1
        continue
    kinds = {kind(r, f) for r, f in hits[row[0]]}
    counts[next((k for k in ("usable", "noninteger", "refuted") if k in kinds),
                "no match")] += 1
print(counts)
```

The no-chain budget check reran that class with `VERIN_RUBI_SECONDS=10` and
a measurement build whose `method="rubi"` step budget was 20,000. The
extension bounds came from a measurement build that read extra rule ids as
extended. Neither build is part of Verin.
