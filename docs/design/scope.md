# Scope

Approved 2026-12-16. Build good bones before going further.

## The first stage (the bones)

- the kernel, execution, and arithmetic;
- `Expression`, `Symbol`, domains, conditions, guards, and construction rules;
- `Function`, `FunctionCall`, and `Operator` as types (built; see [functions and operators](expressions-and-types.md#functions-and-operators));
- the number layers;
- workspaces, settings, the disk cache, laziness, and recording (disk results, negative results, fresh symbols and checkpoints: [status](settings-workspaces-cache.md));
- operation declarations and the generator;
- the Python and C bindings;
- printing and parsing;
- rewriting and `Rule`;
- **Lean certification**, landing with each operation;
- **polynomials:** rings, factoring, gcd, Gröbner bases;
- **linear algebra core;**
- **calculus core:** `derivative`; series (Taylor, Laurent, and Puiseux
  expansions, big-O terms, and the machinery limits need);
- the **frameworks** of `simplify`, `solve`, and `integrate` (steps, methods,
  evidence), with their algorithms filled in afterwards;
- elementary functions;
- **OpenSymbolicRules support and the Lean-proved Rubi rules** (added
  2026-12-17): an engine that loads and runs OSR rule files as specified
  (passing OSR's conformance suites), Rubi integration with the rules OSR has
  proved in Lean for the variable's domain (real or complex), and
  certificates that cite those proofs. Design in `osr.md`.
- **units core,** as the first plug-in crate, never in the kernel: dimensions
  with rational exponents as a build-time fact, quantity arithmetic with
  dimension checks at construction, SI base and common derived units,
  `quantity=` on `Symbol`, and `.convert_units` within SI.

## Implementation status

[The bones audit](bones-status.md) records what is built, what has only a
partial implementation or binding, and what remains in size order. The core
engines and common operation path exist, including the closed-real
[numeric stack](numbers.md). Full conditions/assumptions, laziness/recording
and the ring-valued API are not complete. The audit separates landed units work from the series/simplify
and C session work on other branches.

## Designed, pending

These keep their approved designs (in the symrs repository's docs) and wait
until the bones exist:

- frames and vector calculus (`Frame`, `Coordinates`, gradient, divergence,
  curl, Laplacian, line integrals);
- vectors and points, geometric algebra;
- geometric transforms (rotations, rigid and affine transforms, scaling,
  reflections);
- geometry (`Shape`, surfaces, triangles, planes, spheres, rays, segments);
- mechanics (approved direction only);
- operator spectra (eigenvalues, adjoints, perturbation series);
- sequences, OEIS, recognition, and guessing;
- number recognition;
- series acceleration and generalized sums;
- plotting;
- code generation and compiled evaluation;
- Rubi's rule base;
- ODE rule packs;
- tensors;
- finite differences;
- symbolic regression;
- external systems (`method="maple"` and similar);
- the Wolfram dialect;
- notebooks built on marimo, including a converter from Wolfram notebooks
  (`.nb`) to Verin marimo notebooks (builds on the Wolfram dialect and on
  plotting);
- the special-function catalog beyond the elementary functions;
- units beyond the core: other unit systems, quantity kinds, offset and
  logarithmic units, the full catalog.
