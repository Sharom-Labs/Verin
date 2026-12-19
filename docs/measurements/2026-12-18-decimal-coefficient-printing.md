# Retired instructions for decimal coefficients in text and LaTeX

A polynomial printer with hundreds of multiprecision coefficients used
to allocate a decimal string and intermediate quotients for each
integer. For short multiword magnitudes, the printer now divides the
owned scratch limbs into decimal chunks and appends the digits once
from stack storage. The arithmetic layer still renders larger
magnitudes. Both text and LaTeX use the same helper.

Paired release runs against `6086c2d9`, five process pairs and five runs
per process, with the same selection for A/A. Construction of the
polynomial is outside the counted region. All checked renderings stayed
correct, and no reference engine was rerun. The comparison also enabled
an independent Jacobian change not involved in these print runs.

| Workload | Before | After | Change |
| --- | ---: | ---: | ---: |
| `TimePolyPrintin.time_str[2]` | 12,331,112 | 4,381,784 | −64.47% |
| `TimePolyPrintin.time_latex[2]` | 11,611,694 | 4,178,877 | −64.01% |
