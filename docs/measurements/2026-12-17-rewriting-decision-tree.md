# Rewriting: decision tree against linear trial (2026-12-17)

Retired instructions (macOS, Apple Silicon, `proc_pid_rusage`), release build,
median of 7 runs after a warm-up, one fresh workspace per rule count. Script:
`cargo test --release -p cedar-rewriting --test rewriting decision_tree_cost -- --ignored --nocapture --test-threads 1`
(`crates/rewriting/tests/rewriting/measurement.rs`). Branch `rewriting`.

This is a **micro-benchmark of the matcher on synthetic rules**, not a workload
benchmark. The rules are Rubi-shaped:
`integrate(x^m. (a. + b. x)^n. u_k(x), x) → k`, with `m`, `n`, `a`, `b`
defaulting (as Rubi's `a_.`), one function head `u_k` per rule. The subject
`integrate(t^2 (1 + 3t)^5 u_{N-1}(t), t)` matches only the last rule, the worst
case for linear trial.

| Rules | Tree | Linear trial | Linear / tree | Build rules + compile |
|---:|---:|---:|---:|---:|
| 1 | 61,922 | 42,844 | 0.7x | 842,975 |
| 100 | 61,394 | 385,385 | 6.3x | 21,263,088 |
| 1,000 | 56,212 | 3,253,764 | 57.9x | 197,124,738 |

- The tree's cost stays flat: one walk of the subject (a hash probe per node),
  the subject's 128-bit signature, then the candidates. Here the commutative
  product is keyed by its representative argument head `u_k`, so exactly one
  candidate remains at every size.
- With one rule the tree costs about 19,000 instructions more than trying the
  rule directly (net walk and signature, both computed afresh per call;
  `replace_matching` memoizes signatures across a pass).
- A failed rule costs about 3,200 instructions in linear trial: the commutative
  matcher matches calls that must keep their head first and fails at once when
  no argument has that head. Before that pre-check a failed rule cost about
  75,000 (linear trial on 1,000 rules: 74.9 M).
- One successful match of this pattern costs about 40,000 instructions
  (backtracking over the product's factors, the default exponents, the
  linear base, and building the combined pieces). Not yet optimized.
- Building and compiling a rule costs about 200,000 instructions (canonical
  numbering builds the rule body through construction; compiling walks it).
  Rule bases are meant to be compiled once and cached on their content hash.
