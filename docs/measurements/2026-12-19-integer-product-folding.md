# Fold a short product's small integer coefficient directly

The multiplication rule already inspects the factors to decide if they
can combine. When a short product's integer prefix fits a signed word
and no other factors can merge, accumulate the prefix during that scan
and replace it with one coefficient. Overflow, other possible rewrites,
and proof recording keep the full product rule.

In five fresh process pairs with three runs per process, the Gait2D
Jacobian took **34,148,014 → 31,191,648 retired instructions (1.095×)**.
Both builds matched 17 of 18 selected answers; the one pre-existing
unverified answer was unchanged. No slowdown was detected in this
focused comparison.
