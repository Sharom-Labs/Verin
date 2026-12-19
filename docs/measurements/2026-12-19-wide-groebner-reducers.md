# Retired instructions for widening integer Gröbner reductions

When a coefficient being eliminated spans multiple words, the extra
coefficient products of a long reducer can dominate the reduction.
Among applicable reducers prefer the one with the fewest terms, keeping
the previous order on ties. A one-term reducer ends the search. Small
integer coefficients and division over a field keep first-match order.
The change affects scheduling, not the reduced basis.

Paired release counts, 5 process pairs and
5 measured runs per process. The same selection's
A/A median absolute log ratio was 0.0086.
All eleven Gröbner answers matched their stored expectations and none
were slower beyond the measured tolerance. The measured region excludes
input construction and answer checking. Reference engines were not rerun.

| Workload | Before | After | Change |
| --- | ---: | ---: | ---: |
| `test_benchmark_katsura_4[lex]` | 8,037,809 | 7,151,210 | -11.03% |
| `test_benchmark_czichowski[lex]` | 413,225,163 | 264,095,270 | -36.09% |
| `test_benchmark_czichowski[grlex]` | 3,230,115,141 | 2,558,208,254 | -20.80% |
