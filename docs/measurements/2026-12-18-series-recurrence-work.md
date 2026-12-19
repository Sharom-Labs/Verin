# Retired instructions for truncated series in limits and expansions

Nested limits spend time expanding elementary functions into truncated
series. Series addition and multiplication now borrow a series already
in the required exponent units. The exponential, logarithm, and sine and
cosine recurrences borrow coefficients and only iterate over the known
coefficient range. Splitting off a constant at a regular point removes
it directly rather than constructing and adding its negation.

Paired release comparison against `9aa1dc11`, five process pairs and five
measured runs per process. Only CAS work is counted. The matched A/A run
showed a 0.52%–2.73% spread across these workloads. No reference systems
were rerun. All 11 results stayed correct; ten workloads improved beyond
the per-workload noise floor and one stayed within it.

| Workload | Before | After | Change |
| --- | ---: | ---: | ---: |
| Gruntz limit examples | 87,076,126 | 79,746,704 | −8.42% |
| Ring series suite | 8,730,745 | 8,396,145 | −3.83% |
| `cos(a^(2/5) + a^(2/3) + a)` series | 303,075 | 255,009 | −15.86% |
