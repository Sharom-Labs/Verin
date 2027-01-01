# Verin design

Every page records decisions with the date they were approved. Anything marked
**proposed** or **open** is not decided yet.

| Page | What it covers |
|---|---|
| [Principles](principles.md) | Priorities, the Lean principle, naming, and the free-function rule |
| [Architecture](architecture.md) | Crates and layering, the Rust and C surface, the kernel, operation declarations, verification-friendly code |
| [Expressions and types](expressions-and-types.md) | The class tree: symbols, functions, operators, constants, conditions, sets, matrices, rings |
| [Construction and conditions](construction-and-conditions.md) | Build-time facts, guards, `.assume`, `.always()`, `hold` |
| [Keeping conditions](keeping-conditions.md) | Every place that reads an expression into another representation, and how the input's domain survives (written, not built) |
| [Numbers](numbers.md) | Exact numbers, `Float`, `Approximation`, precision and rounding, infinities |
| [Evaluation and laziness](evaluation-and-laziness.md) | Eager by default, `.lazy()`, deferred operations, `.evaluate()` |
| [Settings, workspaces, and the cache](settings-workspaces-cache.md) | `settings`, `Workspace`, the disk cache, `save` and `load`, limits |
| [Printing and parsing](printing-and-parsing.md) | `str`, `repr`, LaTeX, `Expression.parse`, decorations |
| [Core function rules](core-function-rules.md) | Add, multiply, power: each rule, its validity condition, guard, and Lean theorem (`lean/Verin/Rules`) |
| [Complex-part rules](complex-part-rules.md) | `abs`, `conjugate`, `real_part`, `imaginary_part`, `sign`, `phase`: rules, facts, Lean theorems, enclosures, derivatives (as built, names pending approval) |
| [Special function theorems](special-function-theorems.md) | Lean theorems about the integral functions, Lambert W, elliptic integrals, hypergeometric series, Bessel, and Airy functions: domains, symmetries, connections, limits (proved, not cited yet) |
| [Elementary function rules](elementary-function-rules.md) | `exp`, `log`, `sin`, `cos`, `tan`, `sqrt`, `pi`, `E`, `I`: rules, facts, Lean theorems, enclosures (as built, pending approval) |
| [Piecewise values](piecewise.md) | `Piecewise(..., otherwise=...)`: canonical form, guards on branches, substitution, evaluation, derivatives, printing, completeness (as built on the `piecewise` branch, names pending approval) |
| [Solving](solving.md) | `solve`: the `Solution` value (cases of sets, unevaluated `solve(...)` for unsolved regions), methods, accessors, the `substitute_solutions` checker, workloads (as built on the `solve` branch, names proposed) |
| [Real inequalities](real-inequalities.md) | Polynomial inequalities over the reals: solutions, quantifier elimination, least and greatest values, certificates, limits (built and tested, not linked; names proposed) |
| [Integration](integration.md) | `integrate` first; the shared operation framework; unevaluated results when no method succeeds |
| [Ordinary differential equations](ordinary-differential-equations.md) | The internal algorithms, the check every solution passes, and the open interface questions (nothing decided, not linked) |
| [Integration of algebraic functions](algebraic-integration.md) | The algebraic case of Risch's problem after Trager, Davenport, and Bronstein: integral bases, residues, torsion of divisors, proofs that no elementary integral exists, letters with exact conditions, Legendre's normal forms, comparison with FriCAS (built; the last method of `integrate`, which does not report the proofs yet) |
| [Completing the Risch algorithm](risch-completion.md) | What is missing for a complete decision over transcendental towers, compared with FriCAS; the uniform algorithm with tangents, arctangents, and letters, integrals with `Ei`, `erf`, and related functions, and the design for mixed towers, which is not written |
| [Algebraic numbers](algebraic-numbers.md) | `root(#1 ↦ p(#1), k)`: canonical form, radical folding, root order, isolation, enclosures, checker (proposed, built on the `algebraic-numbers` branch) |
| [Vectors and vector calculus](vector-calculus.md) | Standard-frame vectors and points, followed by frame transforms, coordinates, and vector calculus |
| [Derivatives](derivatives.md) | `derivative` and `jacobian`: rules, conditions, speed, the `taylor_at_points` checker; unapplied functions (proposed) |
| [Series expansions](series.md) | `series_expansion`: Taylor, Laurent, and Puiseux series with big-O remainders, branch cuts, the `taylor_coefficients` checker (as built on the `series` branch, names partly approved) |
| [Sums](sum.md) and [products](product.md) | Designed discrete operations; proved nonexistence returns `NoLimit`. |
| [Recurrences and summation](recurrences-and-summation.md) | Linear recurrences, sums in difference fields, infinite sums and products, certificates (internal crate, not linked; surface proposed) |
| [Limits](limits.md) | `limit`: continuity, leading terms of expansions, Gruntz's algorithm, parameter case splits, `NoLimit` values (approved 2026-12-18) |
| [Gröbner bases](groebner-bases.md) | `groebner_basis`, `reduce`, `is_in_ideal`, `is_zero_dimensional`: orders, algorithms, certificates, workloads (as built, names proposed); F4, and cofactors from it; number fields and parameters (not reachable from Python yet) |
| [Asymptotic expansions](asymptotics.md) | Expansions in scales of exp-log functions, special functions at infinity, limits superior and inferior, limits in several variables, and integrals with a large parameter (proposed; used by `limit` only) |
| [Gröbner bases](groebner-bases.md) | `groebner_basis`, `reduce`, `is_in_ideal`, `is_zero_dimensional`: orders, algorithm, certificates, workloads (as built, names proposed) |
| [Polynomial arithmetic](polynomial-arithmetic.md) | Products by transforms, modular exact division, lattice recombination with any leading coefficient, sparse Hensel lifting, resultants by evaluation: conditions, proofs, measurements, limits (built) |
| [Cedar against Mathematica](mathematica-comparison.md) | How speed is compared with Mathematica (instructions in the kernel, checked answers), the sweeps and workload translations, results and status |
| [OpenSymbolicRules and Rubi](osr.md) | Loading OSR v1 rule files, the term mapping, the reference engine and conformance, Rubi integration by Lean-certified rules (`method="rubi"`), domains, certification, the Lean version problem (proposed, built on the `osr` branch) |
| [Rewriting](rewriting.md) | `Rule`, `PatternVariable`, `replace_matching`, Python-backed functions |
| [Parallelism](parallelism.md) | Worker contexts, the pool, thresholds, determinism across thread counts, limits, measurement, defaults, where parallelism pays (proposed; the multi-modular determinant built on the `parallelism` branch) |
| [Certification](certification.md) | Evidence levels, checkers, recording, the Lean bridge |
| [Construction theorems](construction-theorems.md) | Lean theorems about calls with any number of arguments, their conditions, roots, rounding, and quantities (proved, not cited yet) |
| [Construction proof census](construction-proof-census.md) | Which construction rules have a Lean proof, and a proposal so none can be forgotten |
| [Checker extraction](checker-extraction.md) | Plan to extract the exact checkers with Aeneas and prove them sound: inventory, restructuring, Lean statements, stages, and soundness bugs found (proposed) |
| [Lean checkers for certificates](lean-certificate-checkers.md) | `lean/Verin/Certificates`: for each kind of certificate a Boolean check for Lean's kernel, and the theorem it proves (proposed; compiled, not yet emitted) |
| [Formats](formats.md) | Versioned binary formats: header, determinism, the expression table (proposed) |
| [Errors](errors.md) | The error hierarchy |
| [The C API](c-api.md) | Handles, workspaces and contexts, errors, strings, generated typed functions, the generic entry point (proposed) |
| [Scope](scope.md) | What the first stage (the "bones") includes, and what waits |
| [Open questions](open-questions.md) | What is still to be designed |
