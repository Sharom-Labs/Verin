# Reusing buffers in Gröbner reduction

Each reduction merges sorted terms into a second polynomial, then swaps
that polynomial with the input. Subsequent steps reuse the same two term
buffers and the same shifted-exponent row. The coefficient arithmetic,
divisor choice, term order, and overflow checks are unchanged.

Paired retired instructions for exact Gröbner bases on the real workload
corpus, before and after the buffer change, in five fresh process pairs
with three repeats per process. All eleven stored answers matched. The
five rows not shown below were within the observed comparison floor;
no slowdown was detected in this group.

| Workload | Before | After | Before / after |
| --- | ---: | ---: | ---: |
| `vertex_color_12_vertices_23_edges` | 37,004,005 | 33,442,009 | 1.11× |
| `vertex_color_12_vertices_24_edges` | 34,548,494 | 31,968,266 | 1.08× |
| `minpoly[lex]` | 3,795,298 | 3,580,049 | 1.06× |
| `katsura_4[grlex]` | 1,480,431 | 1,383,961 | 1.07× |
| `cyclic_4[lex]` | 1,189,783 | 1,132,340 | 1.05× |
| `cyclic_4[grlex]` | 1,042,246 | 999,366 | 1.04× |
