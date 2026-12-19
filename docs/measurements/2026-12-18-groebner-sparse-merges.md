# Retired instructions for sparse Gröbner reductions

The graph-coloring workloads spent much of basis computation comparing
and merging exponent rows. Sparse rows store their total degree first. A
shifted row now checks overflow once on the degree sum: it bounds the
sum for each exponent, so the remaining adds are exact. When reduction
leaves the prefix before the cancelled term unscaled, it copies that
prefix as slices instead of rebuilding the individual rows.

Paired release comparison against `13bba475`, five process pairs with
five runs per process, counting only the CAS work. The global A/A median
absolute log ratio was 0.0047. No slowdown exceeded the per-workload
noise floor among the 11 existing Gröbner workloads. All verified answers
remained correct. No reference system was rerun.

| Workload | Before | After | Change |
| --- | ---: | ---: | ---: |
| Vertex coloring, 12 vertices and 23 edges | 38,057,912 | 35,948,237 | −5.54% |
| Vertex coloring, 12 vertices and 24 edges | 36,303,641 | 33,972,887 | −6.42% |
| Katsura 4, graded lexicographic | 1,471,512 | 1,413,062 | −3.97% |
| Cyclic 4, lexicographic | 1,163,470 | 1,135,033 | −2.44% |
| Cyclic 4, graded lexicographic | 1,019,742 | 990,350 | −2.88% |

The two Czichowski workloads are dominated by large coefficient products,
subtractions, and exact divisions; their counts did not change beyond
the noise floor. An experiment that removed coefficient content sooner
made both workloads slower and is not part of this change.
