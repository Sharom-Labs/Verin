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
