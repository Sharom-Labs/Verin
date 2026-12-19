# Retired instructions for Rubi rule matching

Associative-commutative matching repeatedly built an ordered pattern list,
argument copies, and a list of remaining items for the last variable.
Order each compiled pattern once, after flattening and rewriting powers.
The order within each class of subpatterns is unchanged. During matching,
borrow call arguments, put short argument and occupancy lists on the
stack, and handle zero or one remaining argument without a temporary
vector. Long argument lists still use the same search on slices. The
instance still has to reconstruct the integrand and pass the rule guards.

Paired release counts against the preceding source tree, five process pairs with five
measured runs each. Over these ten workloads the A/A median absolute
log ratio was 0.0012. Counts exclude setup and independent answer checks.
All ten integration answers passed their stored checks, and no reference
system was rerun.

| Workload | Before | After | Change |
| --- | ---: | ---: | ---: |
| Rubi Bondarenko 9 | 33,625,846 | 27,776,260 | −17.40% |
| Rubi Bondarenko 11 | 27,810,790 | 22,807,234 | −17.99% |
| Nested square root | 32,975,417 | 30,234,978 | −8.31% |
| Cubed nested square root | 21,223,350 | 18,110,208 | −14.67% |
| Linear over a quadratic square root | 33,537,930 | 27,489,968 | −18.03% |
| Quadratic radical power reduction | 25,058,845 | 21,845,110 | −12.82% |
| Quadratic square root | 30,763,743 | 24,994,486 | −18.75% |
| Polynomial over a linear square root | 6,829,227 | 3,312,210 | −51.50% |
| Square root of a fractional-linear expression | 31,444,467 | 26,403,358 | −16.03% |

The full paired screen covered 460 real workloads, with 453 verified
answers on both sides. It used 3 process pairs and
3 measured runs per process. Its A/A median absolute log ratio
was 0.0045. 4 apparent slowdowns were remeasured with eleven pairs;
none reproduced beyond the measured tolerance.
