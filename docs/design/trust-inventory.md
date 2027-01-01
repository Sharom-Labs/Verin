# Trust inventory: exact evidence

This is a map of **return paths**, not the [extraction plan](checker-extraction.md)
or the `verified` flags. Baseline: `ab57096`, updated through main `6e3e645` and the fixes below. See
[certification](certification.md) for how to request evidence. A certificate
proves its **claim**, not necessarily the operation that recorded it.

## How to reproduce the census

Run `git grep -nE 'VerinProved|LeanCertified' -- 'crates/*/src/*.rs'` and
`git grep -nE 'checker_if_registered|\.checker\(' -- 'crates/*/src/*.rs'`.
Follow `crates/checking/src/checkers/mod.rs::ALL` through both fields of
`Checks`, plus the separate `rewrite_chain` branch and `units/src/certify.rs`.
The tables cover 46 operations and 40 kinds. Trace `check_at_points` and `check_property` **back to their closures**;
searching for a level in an operation's own file misses almost all matrices.
Check producer `certificates.rs` files against `certificate/claims.rs`,
`recording/trace.rs::certificate` and `claim_is_bound`. Finally follow
`lean/mod.rs::theorem` and `lean/replay.rs::lean_certify_with` independently.
The enum, Python setting parser, benchmark expectation, minimum threshold,
`solutions::worse`, `sampled_evidence` and `covers_claim` don't mint evidence.

Paths below start in `crates/checking/src/checkers/` unless specified.
Theorem names are searchable under `lean/Verin/Verified/Checking/`.
**P** = extracted and proved for the named decision; **U** = unextracted;
**R** = U Rust
statement/proof generator, checked per claim by Lean, *not* a proof of the
generator. **C**, **L**, **N**, **I**, **U/S** mean `verin_proved`,
`lean_certified`, `numerically_checked`, `inconclusive`, `unsupported`.
L is optional, never the ordinary operation checker. Results are for correct
inputs in the indicated fragment; a refutation is not a fallback. A named
boundary below is part of **each** row using it, including certificate rows.
No surviving C route relies on an extracted but unproved decision kernel.
This does not mean all adapters are proved.

The `gosper_sum`, `wz_sum`, and `creative_telescoping` certificate kinds
replay the recorded rational identity and endpoint checks in `discrete.rs`
without rerunning the search. The producer and replay share the reading of
the claim and the checks. Successful replay is **I** rather than independent
exact proof (**C**); a failed replay still refutes the certificate. The sum
and product declarations do not advertise a verified checker.

## Shared code and adapter obligations

- **K** (all rows, U): kernel `Ctx::view`, registry and builtin IDs, symbol
  definitions/domains, `facts`/`stored_facts`, exact literal conversion,
  same-world expression handles, tuple/list decoding, argument defaults,
  slot assignment and shape/index checks. Trust that these represent the
  actual claim, that guards are preserved and that equality of canonical
  storage reflects equality of values. `construct_builtin`, `guarded`,
  `integer`, `rational`, `slot`, `function_value` and tuple construction
  can normalize terms. `check`, `run` and `registry` thread execution and
  resolve the names used by the readers. Errors,
  budgets and `Run::check` may stop a check, not prove one. Extraction also
  trusts the Rust→Charon→Aeneas link and external execution types. No
  theorem here verifies the dispatcher, FFI, recorder or kernel interner.
- **C0**: `sampling::sample` → `closed::proves` → core closed evaluator
  (`closed_claim_sound`, `eval_sound`). U: `symbols_and_functions`, tree
  lowering (`closed::{read,call,all,binary,select,literal,opaque,proposal}`),
  condition/guard lists, call tags, comparison and literal tables.
  With no request the *other* closed shortcut trusts the callback's verdict;
  `evaluate::Evaluator` and `truth` use closed evaluation there. **S** is the
  nonproof path: `points::Sampler`, content hashes, symbol/domain facts,
  function samples, `Evaluator`, `piecewise`, `undefined`, registry enclosure
  hooks (`property`), `domain_facts`, `compare` for symbol sort, boxes,
  `agreement`, `finish`. `sampling::refuted` may call `power`, `multiply`,
  `add` for counterexamples. Closed boxes are not exact. An
  `at_some_point` nonzero/definedness witness is an adapter premise, not
  proof that a sampled identity holds everywhere.
- **I0**: `polynomial/reading::prove_identity` → `core/claim::proves`
  (`expand_sound`). U: `split`, finite-symbol filter, `Atoms::of`, `Tree`,
  `lower_subject`, shared guard removal, partial opaque atom identity,
  radical and domain interpretation (`literal`, `lower`, `associative`,
  `integer_exponent`, `is_imaginary_unit`, `mentions`, `flatten`, `hides`,
  `cancels_atom` for polynomial reads). **E0**: `polynomial/euler::exact`
  (`euler_identity_sound`), U `Coordinates::{literal,symbol,linear,propose,
  lower,side}`, frequency denominator, finite-domain and guard matching.
  Rust `same_rational_function`, `valid_denominators` and `reduce_relations`
  (including construction of sine) are not this proof.
- **A**: U `Atoms::{of,read,polynomial}`, `InVariable::{new,coefficients,
  degree,degree_shown,join}`, `arithmetic::Polynomial` sparse map, `split`,
  `CertificatePolynomials::pack`, exponent widths, real/imaginary pairing,
  `variable::decide` guard sets, result equality and sequence alignment.
  `nonzero_by_value` trusts symbol independence or an S point whose value
  excludes zero; without it the formal degree need not be the actual degree.
  **D** adds U `sylvester::{gaussian_coefficients,column,constant_resultant,
  constant_subresultant,point_determinant,unpack}`, size bounds, matrix
  dimensions and index choices. P `Algebra/Sylvester.determinant_spec`,
  `resultant_matrix`, `subresultant_coefficients`, `Bareiss.sylvester_spec`
  and `Bareiss.determinant_spec` cover the numeric and symbolic determinants.
- **M**: `matrices/mod.rs::{rows,matrix_at,input_at,output_at,scalar_at,
  run_check}`, `arithmetic::row_reduce`, C0/S. U: guard splitting, rectangular
  row-major packing, signs, dimensions, vector orientations, index decoding,
  loop coverage and equality/Boolean assembly. P `Stores.read`, `rowReduce`,
  `Reduction.rank`, `multiply`, `identity`. Products and elimination are
  proved, including the Boolean comparisons (`Comparison.lean`: `same`,
  `solves`, `inverse`, `zero`, `checkPower`). Trust the caller to compare
  the right matrices with matching shapes, not the arithmetic.
  Typical **M result**: C on closed rational matrices, N on evaluable symbolic
  matrices, I or U/S if not enough points. No tuple replay in Lean.
- **T**: U `derivatives::check_claims`, `components`, Taylor coefficients,
  cut checks and S. P scalar path `polynomial/euler/derivative::exact` →
  `core/derivative::{check,primitive}` (`derivative_sound`, `direct_log_sound`,
  `antiderivative_sound`). Trust E0, `Coordinates::source`, differentiation
  slot 1, chain slots, `slit_guard`, `discharge`, positivity and real/complex
  facts. No engine differentiator. **G** extends T with U `rows`,
  `exact_grid` and `euler/derivative::partial`, trusting row-major source
  and answer slots and column-variable assignment (`Presents`). P `grid_sound`
  checks count and each partial including `cut_free`; `jacobian_sound` and
  `matrix_derivative_sound` give the analytic results. **J**: U `series/exact::header`,
  `Path::read`, `chart::{series,scaled,unit,degree,at,read,circular,check}`,
  local-variable changes, side,
  exponents, logs, coefficient and truncation decoding; P `jet::check`
  (`series_sound`, `series_path_sound`, `both_sides_sound`). Native sparse
  `exact::verify`, `pole_hint` and Taylor results alone cannot raise to C.
  `exact::{basis,leading}` rebuild coordinates via `add`, `multiply`, `power`;
  `jets::split` constructs positive powers for the Taylor fallback.
- **Z**: U `solutions::{read_forms,read_cases,union_parts,set_elements,
  difference,complete,verified_member}`, `closed::solution_trees`, unknown
  and domain checks, simultaneous bindings and header. `witness::{dense,
  euclid,bezout,polynomial,combination}` and polynomial-library division,
  Gröbner and cofactor search are proposals. P `residual_sound`,
  `substitute_sound`, `members_sound`, `count_sound`, `solve_sound`. The
  separate substitution sampler constructs `Element` and rebinds the old
  environment; even exact members do not prove completeness.
- **F**: P `Structure.relative_sound`, `squarefree_sound`, `rational_sound`,
  `ZassenhausReplay.sound`. U `factored::{factored,proper_factor,irreducible_in,
  lowest_terms}` separates positive powers and primitive bases, checks integer
  content and independence and visits every pair. `bezout::{search,reduce,
  difference,local,unit,relative,square_free}` supplies cofactors and visits
  every axis; constant-unit identities also work with dependent atoms.
  `roots/irreducible::{special_proof,proved_with_search,in_proof_scope,check,
  modulus,frobenius}`, `witness::{bounded_witness,reduction,split,lift}` and
  modular polynomial division, extended Euclid and lifting propose or route
  checks. Trust dense coefficient order, sign, leading term, degree and
  modulus/field association, capacity bounds and coverage, not a library
  factorization. Bounded general replay checks prime, separability, images,
  Frobenius, lifted product and subset exclusions. No multivariate
  irreducibility claim.
- **Q**: U `roots/reading::{read_polynomial,read_lambda,read_expanded}`,
  `certificate::{read_factor,read_order,one_root,before,stands_for}`, integer
  content, product layout, factor indices, multiplicities and selection.
  `real::{indexed,check,suffix,singleton}` uses polynomial-library isolation, derivative,
  division and Z witnesses; `tower::{read,bounds,inverse,vanishes,identifies,
  same}` associates generator equations, inverse nonzero witnesses and
  enclosure traces with syntax. `minimal::{canonical_polynomial,proves_root,
  same_root,area}`, `quotient::annihilator`, square-free
  parts, gcd, winding, tie and ball diagnostics may reject or propose, not
  authorize C. These use `certificate::{coprime,is_real,is_point,enclosed,
  vanishes}`, `quotient::{dependence,horner,adjoin,root,power,read,vanishes}`,
  `reading::{dyadic,lower,upper,number,add_at}`, `ties::{pair_sums,projects,
  transition}` and `minimal::possible`;
  `canonical_polynomial` rebuilds terms with `multiply`, `power` and Add.
  P `root_isolation_sound`, `isolate_sound`, `annuls_sound`,
  `Enclosed.sound`, `identifies`, `to_root_sound`. `transition_sound` and
  `mirror_sound` assume actual enclosing rectangles.
- **B**: U `polynomial/groebner::{Reader,decide_basis,check_basis,normalized,
  check_division}`, `terms::{compare,leading,add_multiple,multiply,divides,
  remainder,s_polynomial,coprime,add_exponents}`,
  primitive content, sortedness, cofactor rows and modulus. Abstract
  `Verin.Rules.buchbergerCriterion` is not a proof of this Rust traversal.
- **R** (all L rows): U `check_certificate`, `claim_is_bound`, registry kind,
  `lean::theorem`, `Terms`, binder/domain translation, definedness, imports,
  proof text, `Coverage`, `covers_claim`, slot ordering, project, verdict cache
  and `verin_lean::check` (or the supplied callback to `lean_certify_with`).
  `Terms::{local,release,require_finite_symbol,real_symbol,variable,tree,
  call_tree,condition_tree,domain,render,condition,side,call_side,render_side,
  partial_guard}`, `binders` and `domain_hypotheses` connect source to
  propositions. `lean/series` uses `add` to match the shifted variable;
  `lean/roots/isolation::witness` calls `power`, `add`, `multiply` for
  radical witnesses. Neither is an engine call to solve the problem.
  Trust statement fidelity, cache and runner. Lean checks the emitted
  statement, not that it was the right statement. `Failed` stops; `Partial`
  and narrow fallback successes do not upgrade. GCD and factorization need
  C as well. `equation_claim` can certify an explicit guarded equality or
  implication **as such** even under another kind; this never proves that
  kind's normal tuple payload. `Recording::certificate` searches matching
  operation, inputs and output, otherwise builds a rewrite chain for the
  supported claim names only.

## Public evidence entry points

These are Rust interfaces rather than additional operation names.

| Entry | Deciding path | Boundary and typical result |
|---|---|---|
| `check_claim` | `split_guards`, P C0 or reflexivity (`Eq.refl`) | S `defined_somewhere` for equal handles; C closed/reflexive, N symbolic |
| `check_step` | P E0 `step` or C0 | `assumed::step_conditions`, raw arguments, function ID and output; C Euler/closed, N sampled |
| `check_certificate` | U dispatch, P cores as below | `claim_is_bound`, kind and cite handling; never grants L |
| `Recording::certify` | U `certificate`, `trace_before`, `certify_with_lean` | C via certificate, L only with Lean requested, project and successful R |
| `lean_certify` | R `lean_certify_with` | project and cache; L only on covering acceptance, otherwise retains Verin level |
| `lean_certify_with` | R supplied runner | **trust the callback**: an accepted verdict is not independently rerun |

## Public operations

| Operation | Checker and status | Remaining native work / obligation | Typical direct level; recorded claim |
|---|---|---|---|
| `simplify` | `check_simplify`, P I0/E0/C0 | U same handle (`rfl`); S | C unchanged or rational/trig identity; N sampled; `rewrite_chain` |
| `assume` | `check_assume`, P C0 | S; condition truth and undefined branch | C closed; N symbolic; `rewrite_chain` |
| `replace_matching` | `check_replace_matching`, P C0 | U reflexivity; S; `certificate/claims` calls engine `rule`, `as_equation` for premises | C unchanged/closed; I on disagreement, N sampled; `rewrite_chain` |
| `convert_units` | `crates/units/src/certify::check`, P `units_sound` | U `Reader::lower`, facts, `unit_of`, catalogue, dimensions, prefix/π scale, `units_in`, `collect_units`, `mentions_unit`, `coherent` check target form | C exact monomials; U/S sums |
| `lift_repeated` | `lifted::check_lifted_payload`, P `lifted_definitions_spec` | U `tree`, `children`, `Lexical::before`, `compare`, scope, scalar facts, commutative tags | C ordered substitutions; I unsupported trees |
| `expand` | `polynomial::check_expand`, P I0 | `check_one`, `identity`, S | C polynomial; `expansion` |
| `together` | `polynomial::check_together`, P I0 | `check_one`, guards and S | C rational; `expansion` |
| `factor` | `check_factor`, P I0 + `factor_sound` | A+F; primitive content, powers, pair coverage | C supported primitive factors; I outside replay; `factorization` |
| `cancel` | `check_cancel`, P I0 + `cancel_sound` | A+F; match presented numerator and denominator | C checked lowest terms; `cancellation` checks the input and result as partial values |
| `gcd` | `polynomial/gcd::replay`, P `gcd_cofactors_spec`, `gcd_of_identities`, `gcd_disjoint`, `gcd_relative` | A+F; `divide`, disjoint supports, `normalized`, `content::{denominator,integral,coprime_contents,gaussian_gcd,nearest,is_unit,leading}` and `ctx.compare` generator order; `coprime` refutation only | C Bézout/disjoint, I otherwise |
| `degree` | `degree::check`, P `degree_spec` | A; `orders`, `shown_degree`, variable set and leading witness | C symbols; U/S hidden variable |
| `pseudo_remainder` | `remainder::check`, P `pseudo_division_spec`, `short_pseudo_spec` | A; U `remainder` proposes quotient, `by_quotient` packs leading coefficient; S | C bounded division; N/I fallback |
| `resultant` | `resultant::resultant`, P D | A+D, `exact_resultant`, zero convention | C small dense or symbolic; N/I large |
| `discriminant` | `resultant::discriminant`, P D + `discriminant_spec` | A+D, formal derivative coefficients, `exact_discriminant`, parity and leading term | C small; N/I large |
| `subresultants` | `subresultants::check`, P D | A+D, `exact_subresultant`, degree sequence, terminal zero, U reflexive zero-input case | C small; N/I large |
| `groebner_basis` | U B `check_groebner_basis` | no cofactor rows on direct calls | I rational; U/S modular |
| `reduce` | U B `check_reduce` | deterministic divisor order and recomputation | I rational; U/S modular |
| `is_in_ideal` | U `check_through_certificate` | B; recorded zero remainder encodes membership | I; `ideal_membership` |
| `is_zero_dimensional` | U `check_through_certificate` | B; leading monomial criterion outside claim | I; records **basis only** |
| `derivative` | `derivatives::check_derivative_claim`, P T/G `matrix_derivative_sound` | same variable per entry, `with` guards on fallback | C first scalar or unguarded polynomial matrix; N higher |
| `jacobian` | P `check_jacobian_claim`, G `jacobian_sound` | row-major functions, column variables, guards, entry pairing | C unguarded polynomial/trig; N guarded |
| `integrate` | `antiderivative::check`, P T | U `avoids_identically_zero_poles`, `same_rational_function` rejection only | C polynomial primitive; N/I wider; `antiderivative` |
| `series_expansion` | `series::check_claim`, P J | `read`, `mentions`, guards, S | C supported local jets; N symbolic fallback |
| `limit` | `limits::check`, P J `limit_sound`, `limit_pole_sound` | `rational::{leading,check}`, `jets::{finite,pole}`, `closed::finite_jet`, sign, parity, outcome and side matching, U reflexive unevaluated problem | C rational/poles; N/I Taylor fallback |
| `solve` | `solutions::check_payload`, P Z `solve_sound` | Z; single unrestricted complex unknown and complete list required | C supported finite polynomial; N members only; U/S unsolved |
| `all_roots` | U `roots::check_roots` | Q; `located`, `widen`, square-free count and order sample | N/I direct; `root_isolation` |
| `real_roots` | U `roots::check_roots` | Q; same sample, not real completeness | N/I direct; `root_isolation` |
| `root_of` | U `roots::check_roots` | Q; same sample, not index proof | N/I direct; `root_isolation` |
| `minimal_polynomial` | `roots/minimal::operation`, P Q `minimal_tower_replay_sound` | Q+F; sign/content and variable, irreducibility required | C rational or supported radical; I if either check declines |
| `to_root` | `roots/minimal::operation`, P Q `to_root_sound` | Q; common singleton, disjoint area refutation | C real radical; I complex |
| `determinant` | P M `check_determinant`, `determinant` | scalar equality, square shape | M result |
| `inverse` | P M `check_inverse`, `inverse` | `inverse_of`; square inverse criterion | M result |
| `linear_solve` | P M `check_linear_solve`, `solves` | right-hand side, AX=B, not uniqueness | M result |
| `matrix_power` | P M `power::check`, `checkPower` | `check_power`, signed exponent and inverse case | M result |
| `is_nilpotent` | P M `nilpotent::check`, `nilpotent` | condition truth, dimension exponent, zero comparison | M result |
| `row_reduce` | P M `check_row_reduce`, `rref` | matrix equality | M result |
| `echelon_form` | P M `spaces::check_echelon`, `echelonForm` | shape and echelon comparison | M result |
| `rank` | P M `check_rank`, `Reduction.rank` | pivot count and integer conversion | M result; no own kind |
| `pivot_columns` | P M `check_pivot_columns`, `rowReduce`, `pivotCount` | ordered pivot indices and conversion | M result; no own kind |
| `null_space` | P M `check_null_space`, `kernelSize`, `kernelBasis` | assemble kernel products, rank and cardinality | M result |
| `row_space` | P M `spaces::check_basis`, `rowBasis`, `rows` | row stacking and rank | M result |
| `column_space` | P M `spaces::check_basis`, `columnIs`, `columns` | pivot order and column extraction | M result |
| `cofactor` | P M `cofactors::check_one`, `cofactor` | indices and scalar | M result |
| `cofactor_matrix` | P M `cofactors::check_cofactors`, `cofactor` | coordinate loop | M result |
| `adjugate` | P M `cofactors::check_cofactors`, `cofactor` | transposed coordinate loop | M result |
| `characteristic_polynomial` | U `check_characteristic_polynomial`, P M `determinant` at a point | sample the mandatory symbol, build tI−A | N, not polynomial equality |

## Certificate kinds

Each row includes K, its operation row's native obligations and, where
applicable, R. Tuple equality or the indicated selection in `claim_is_bound`
is required for C. “Same” means the **same checker and proof**, not merely
the same algorithm in another crate. The last column concerns the normal
producer payload, not a hand-made equation with a different kind tag.

| Kind | Checker / proof | Extra native obligations; optional replay generator | Typical level |
|---|---|---|---|
| `rewrite_chain` | `check_certificate` → P I0/E0/C0 | `chain_payload`, `rewrite_chain_steps`, known cites, `step_conditions`, guard reconstruction, `check_step`, `check_claim`, `defined_somewhere`; R `equation_claim`, `step_lemma` | C rational or reflexive, N sampled; L supported equations |
| `unit_conversion` | U no certificate callback | registered name only; `convert_units` uses the independent operation checker | U/S |
| `lifted_definitions` | P `lifted::check_lifted_payload`, `lifted_definitions_spec` | earlier definitions only, original and reduced trees | C |
| `expansion` | P `check_identity_certificate`, `expand_sound` | input and result bound to equality; R `identity_claim` | C; L polynomial |
| `factorization` | P I0 `factorization_sound` | A+F `check_factorization_certificate`; R `identity_claim` only with C | C supported; L conditional |
| `gcd_cofactors` | P `check_gcd_payload`, `gcd_cofactors_spec`, `gcd_of_identities`, `gcd_disjoint`, `gcd_relative` | first three fields; R `polynomial::gcd` needs C for normalization | C witness; L supported rational tuples |
| `degree` | P `check_degree_payload`, `degree_spec` | variable tuple and claimed integer | C symbols |
| `pseudo_division` | P `check_pseudo_division_payload`, `pseudo_division_spec`, `short_pseudo_spec` | required quotient not in claim; no fallback on bad witness | C |
| `resultant` | P `check_resultant_payload`, D `sylvester_spec` | same variable binding | C small |
| `discriminant` | P `check_discriminant_payload`, D `discriminant_spec` | same derivative construction | C small |
| `subresultant_sequence` | P `check_subresultant_payload`, D `subresultant_coefficients` | flattened elements match final tuple | C small |
| `groebner_basis` | U B `check_groebner_payload` | R `basis::claim`, `basis`, `trace`, pair reduction, cofactor identities | I; L supported ℚ bases |
| `polynomial_reduction` | U B `check_reduction_payload` | R `basis::claim`, quotient multiply-back and reducedness, not a deterministic algorithm theorem | I; L supported divisions |
| `ideal_membership` | U B `check_membership_payload` | R `basis::claim`, basis plus normal remainder, not an independent Boolean field | I; L supported ideals |
| `derivative` | P T/G `check_derivative_payload`, `derivative_sound`, `matrix_derivative_sound` | order bound and variable decoding | C scalar or matrix first; N higher |
| `jacobian` | P G `check_jacobian_payload`, `jacobian_sound` | variable tuple and dimensions | C polynomial; N slit |
| `antiderivative` | P T `check_antiderivative_payload`, `antiderivative_sound` | canonical first three fields; R `rubi::{read,compose,step_proof,claim}`, rule environments and branch coverage | C simple; L covered Rubi proofs |
| `not_elementary` | U `obstruction::check` | `polynomial`, `expression` (`power`, `construct_builtin`), `value`, `same_rational_function`, `wronskian`, `squarefree` and Liouville case split | I even for exp(−x²) |
| `series_expansion` | P J `check_series_payload`, `series_path_sound` | internal statement check; R `series::{read,split,proof,claim}` | C local jet; L supported paths |
| `limit` | P `limits::check`, `limit_sound`, `limit_pole_sound` | side code; R `limits::claim` or `series/leading::limit` | C simple poles; L supported paths |
| `solution_set` | P Z `solve_sound` | R `solutions::claim` calls `ctx.force` on result and input; `equation`, `completeness`, domain binders | C complete set of one equation in one complex or real unknown, with its cases; members alone raise nothing; L whole sets only |
| `root_isolation` | P Q `certificate::check`, `root_isolation_sound` | R `roots::claim`, `isolation_replay_ready`, `roots/isolation::{entries,sturm,interval,real,complex,witness,root_index,real_nodes}` | C fully real; I mixed; L supported complex rectangles |
| `algebraic_value` | P Q `minimal::replay`, `minimal_tower_replay_sound`, `to_root_sound` | Q+F; unlike direct conversion, both payload modes require proved lifts or special case; R `roots::claim`, `validated`, `roots/minimal::{claim,extended_gcd,normalization}` | C supported radicals; L supported nonlinear |
| `determinant` | P M `determinant` | `matrices::check_certificate` → same scalar | M result |
| `inverse` | P M `inverse` | same square product | M result |
| `linear_solution` | P M `solves` | same matrix/right side/candidate | M result |
| `matrix_power` | P M `checkPower` | `power::check_payload` integer exponent | M result |
| `is_nilpotent` | P M `nilpotent` | same truth decoding | M result |
| `row_reduction` | P M `rref`, `determinant`, `multiply` | same or `check_transform`: invertible T, TA=R, R reduced | M result |
| `echelon_form` | P M `echelonForm` | same shape | M result |
| `kernel_vectors` | P M `kernelBasis` | trailing vector list | M result |
| `row_space` | P M `rowBasis`, `rows` | trailing rows | M result |
| `column_space` | P M `columnIs`, `columns` | trailing columns | M result |
| `cofactor` | P M `cofactor` | `check_cofactor_payload` decodes indices | M result |
| `cofactor_matrix` | P M `cofactor` | same full loop | M result |
| `adjugate` | P M `cofactor` | same transposed loop | M result |
| `characteristic_polynomial` | U sampled shift + P M `determinant` | same indeterminate | N |

## Findings and priorities

1. **F1 — Gröbner**. `level(Found::Holds)`, `check_reduction_payload`
   and `check_reduce` used to promote native arithmetic. Removed all three
   promotions, including membership and the dimension basis subclaim. Kept
   refutations and independent replay.
2. **F2 — non-elementarity**. A native obstruction is not a verified proof of
   the differential-field implication. Successful diagnostics now give I.
3. **F3 — sampler**. A closed Jacobian callback could escape with C, unlike
   scalar Taylor fallback. Cap it at N. The solver already starts its fallback
   at N and only worsens it. Matrix callbacks use the proved M operations;
   the characteristic variable precludes closed success.
4. **F4 — unwitnessed division**. Both `pseudo_remainder` and `gcd` could
   grant C on native recomputation. They now recheck proposed witnesses
   with the extracted certificate kernels. GCD also uses `relative_sound`
   for local witnesses, or accepts two nonzero
   cofactors with disjoint symbol support, by `gcd_disjoint`. Specialization
   by itself never raises evidence. Normalization remains an adapter premise.
5. **F5 — factor structure**. On the baseline `factor`, `factorization` and
   `cancel` still trusted native structure after a proved identity. That mattered
   to L because `covers_claim` relies on C. Resolved by merging main
   `6e3e645`: the separate F proofs are required in addition to `expand_sound`.

Outside the assigned factor and OSR work, the broadest everyday gap was
first differentiation of vectors and matrices: even a polynomial Jacobian
had no exact path. The [grid checker](checker-extraction.md#first-matrix-derivatives-and-jacobians)
now covers these inputs without a new user witness. This took priority over
specialized Gröbner and complex-rectangle paths, which already have per-claim
replay.
