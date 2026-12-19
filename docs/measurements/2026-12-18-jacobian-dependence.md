# Retired instructions for a symbolic gait Jacobian

Differentiation of the gait equations repeatedly finds which of many
variables a shared subexpression mentions. Index the variable masks for
wide Jacobians, including every column when a variable is repeated.
Reuse definedness traversal storage, keep short replacement products on
the stack, and write each derivative directly into the result matrix.

In a paired release run against `6086c2d9`, the existing
`Gait2DDerivatives.time_jacobian[0]` workload used 34,298,514 retired
instructions rather than 39,164,151 (−12.42%). There were five process
pairs, five measured runs per process, and an A/A comparison with the
same selection. The timed region excludes construction of the gait
model and formatting of the answer. The comparison also enabled an
independent formatting change that is not used in this measured region.
No reference system was rerun.
