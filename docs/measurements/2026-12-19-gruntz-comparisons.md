# Avoid repeated scale work in Gruntz limits

Cache the result of comparing each exponential to the variable for one
limit computation. This avoids re-expanding its exponent at infinity.
Start the rewrite with the chosen representative directly: it is the
new scale or its reciprocal, so it needs neither a ratio limit nor a
remainder exponential. Other exponentials still use the general rewrite.

The nineteen limits in `test_gruntz_evaluation` took **80,342,419 →
49,780,859 retired instructions (1.61×)** over five fresh process pairs
with three runs per process. Their stored answers matched; ten related
series workloads also matched, with no detectable slowdown.
