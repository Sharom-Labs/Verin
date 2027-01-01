# Keeping conditions

**Status (2027-01-01): built and tested.** The tables record how the code read
before the mechanism below. They were made by reading, so "open" there is a
question. The generic test at the end has since tried every declared operation
on short inputs, which doesn't close the questions about methods that only long
inputs reach. Names are internal; nothing here changes a public name.

A result may be defined only where its input is, or must carry the condition
that says where. Construction already guarantees this for its own rules
(see [construction and conditions](construction-and-conditions.md)):
`x/x` is `1  (x ≠ 0)`. An operation that reads an expression into another
representation leaves that protection. A polynomial in the generator `log(y)`
doesn't know that `log(y)` is undefined at `y = 0`, so when the generator
cancels, the condition is gone unless the operation puts it back.

The audits of 2026-12-31 found this fault in `discriminant`, `factor`,
`echelon_form`, `matrix_power`, `row_space`, and the symbolic eigenvalues.

## Where expressions are read and written back

"Kept" means that the code attaches the lost conditions; the last column says
how. "Lost" means that a case is known. "Open" means that reading didn't
settle it. The state is that of the code before the
mechanism below; [Converted](#converted) lists what it covers since.

### Polynomials (`algebra`)

| Operation | Read as | Domain | By |
|---|---|---|---|
| `expand` | polynomial in generators | kept | `generator_guards` over the generators, skipped when nothing changed |
| `cancel` | fraction in generators | kept | `removed_definedness` for divided factors, `generator_guards` for generators |
| `apart` | fraction, then one variable | kept | the same two |
| `together` | numerator, factors of the denominator | kept | construction; conditions collected per factor that moves up |
| `gcd` | primitive integer polynomials | partly | `generator_guards` only where the zero test changed an argument. `gcd(log(y), x)` is 1: **lost** |
| `factor` | fraction in generators | **lost** | guards only for a zero numerator; `(log(x)+1)² − log(x)² − 2·log(x)` gave 1 |
| `resultant`, `discriminant`, `pseudo_remainder`, `subresultants` | polynomials in a main variable | **lost** | only the arguments' own guards; `discriminant(x + log(y), x)` gave 1 |
| `groebner_basis`, `reduce` | polynomials in listed variables | **lost** | only the arguments' own guards; a listed variable `log(y)` that cancels leaves nothing |
| `is_in_ideal`, `is_zero_dimensional` | the same | can't be kept | the answer is a bare truth value |
| `degree` | polynomial | can't be kept | the answer is a bare integer; the guards are split off and dropped |
| `coefficient_of` | coefficients of a tree of sums, products, and powers of symbols | kept | refuses any other atom |
| `polynomial_ring.apply`, `.evaluate` | scoped ring elements | kept | coefficients are closed or ring elements; guards split and attached |
| zero normalization (`zero::normalize`) | tree | caller's duty | each caller must compare before and after |

### Matrix entries (`linear-algebra`)

| Operation | Domain | By |
|---|---|---|
| `matrix_add`, `matrix_multiply`, `transpose`, `norm` | kept | entries are built by construction; every entry is used |
| `trace`, `cofactor`, `cofactor_matrix`, `adjugate`, `is_nilpotent`, `rank` | kept | `keep_entry_domains` |
| `determinant`, `characteristic_polynomial`, `minimal_polynomial`, `inverse` | kept | `generator_guards` directly |
| `linear_solve` | kept | `keep_entry_domains` for both arguments |
| `matrix_power` | **lost** for exponents above 1 | only the exponent 0 and negative ones kept the entries' domain: `[[0, log(x)], [0, 0]]²` gave the zero matrix |
| `echelon_form` | **lost** | pivots only: `[[1/x]]` gave `[[1]]` |
| `row_space`, `column_space`, cases | **lost** | pivots only |
| `row_reduce`, `null_space`, cases | kept | `keep_entry_domains` before the cases are split |
| `eigenvectors`, cases | **lost** | the matrix's own guards only |
| `eigenvalues` (symbolic) | **lost** | an eigenvalue doesn't show every entry: `[[1, 1/x], [0, 2]]` |
| `decomposition` (rank, symbolic) | open | starts from the matrix's guards; entries that cancel aren't asked for |
| `contains` of a subspace | open | the vector's and source's guards; entries that cancel in the elimination aren't asked for |
| `pivot_columns` | can't be kept | a bare list; see [the proposal](pivot-columns-conditions-proposal.md) |
| `is_invertible` | can't be kept | a bare truth value |
| `entry`, `row`, `column` | owner's choice | see below |
| `guarded_row_reduce` (for `solve`) | caller's duty | returns pivot conditions only; `solve` records where the equations are defined beside the answer |

### Calculus, series, and limits (`calculus`, `integration`, `discrete`)

| Operation | Read as | Domain | By |
|---|---|---|---|
| `derivative`, `jacobian` | tree, dropping terms | kept | `Definedness`, a reader of its own that knows the named functions' domains |
| `series_expansion` and its arithmetic | truncated coefficients | open | conditions collected by `Requirements`; a coefficient that cancels is built by construction, one that is dropped by truncation isn't asked for |
| `limit` | leading terms | open | guards free of the variable are kept; a parameter's domain is kept only when a leading coefficient shows it |
| `integrate`, rational part | fraction over a parameter field | kept | `generator_guards` of integrand against antiderivative |
| `integrate`, other methods | differential tower, substitutions | open | `with_derivative_guards` keeps what the antiderivative's derivative needs, which isn't compared with the integrand |
| Risch steps that strip a guard (`risch/change.rs`, `trig.rs`, `radical.rs`) | quotient by a differential | kept in the end | the stripped conditions concern an auxiliary quotient; the derivative is compared afterwards |
| sums and products | closed forms | open | collected guards; a cancelled parameter isn't asked for |

### Equations, truth values, and trees

| Operation | Read as | Domain | By |
|---|---|---|---|
| `solve` | forms, polynomials, and matrices in the unknowns | open | the equations' guards plus `Solver::definedness`; a parameter part that cancels inside the polynomial reader isn't asked for |
| factor splitting in `solve` (`cases.rs`) | factors of `factor` | open | the guards of `factor` are dropped there |
| `simplify` | whole tree, rewrites with conditions | kept | each rewrite states its conditions; the input's guards stay |
| `assume`, `distribute_piecewise`, `substitute` | conditions as trees | see branch | repaired on the branch this one starts from |
| membership, comparison | sets and sides | see branch | the same |
| `to_root`, `minimal_polynomial` of a number | closed number | nothing to keep | closed inputs are defined or refused when built |
| `numeric`, `enclosure` | box | nothing to keep | an undefined value raises |
| `to_text`, `to_python`, storage | text, bytes | kept | guards are printed and stored |

### Callers of a decided condition

Facts can settle a condition only where it is defined: `1/a ≠ 0` is true at
every `a` except 0. A caller that then drops the condition drops `a ≠ 0` too.
`verin_rewriting::decide_condition` used to answer `True` for both, so its
callers couldn't tell. It now returns a `Decision`:
`Everywhere(value)`, `WhereDefined(value)`, or `Unknown`. There is no
conversion to a truth value without a choice: `proved()` and `everywhere()`
are strict, and `where_defined(reason)` wants to know what else excludes the
other points.

| Caller | Was | Now |
|---|---|---|
| `integration/cases.rs` `choose` | took one branch without the condition's domain: **lost** | `WhereDefined` leaves the condition as a guard of the branch |
| `integration/rubi/wave.rs` (poles), `rubi/region.rs` | dropped the guard: **lost** | only a condition true everywhere is dropped |
| `integration/rubi/mod.rs` (rule conditions), `rubi/coordinate.rs`, `affine_parts.rs`, `algebraic.rs`, `algebraic/euler.rs`, `algebraic/merge.rs`, `rational/binomial.rs`, `risch/trig.rs` | settled conditions on coefficients without their domain: **lost** | `where_defined`; `integrate` attaches the domain of the integrand's parameters once, at the end |
| `integration/algebraic/binomial.rs`, `rubi/checked.rs` | the variable itself, or an argument containing it | strict |
| `calculus/potential/general.rs` | dropped a requirement: **lost** | strict, then `always` |
| `calculus/series/general.rs` (sum of a logarithm's tail) | dropped the convergence condition: **lost** | strict; a condition false wherever defined refuses |
| `solving/when.rs` `implied` (not a caller, same fault) | ignored the guards `assume` left | a guard that the given condition doesn't state means "not proved" |
| `discrete` `truth` (asks `always`) | the same | `Unknown` where the condition may have no value |
| rule conditions (`rewriting/conditions.rs` `decide`) | asks `always`, declines guarded conditions | unchanged: **open** for a partial condition without a guard |

`verin_core_functions::decide` has the same meaning ("true where defined") and
about 45 more callers, in `solving` (through `build::decide`),
`linear-algebra`, `sets`, and `conditions`. They were listed but not traced:
**open**. `piecewise` construction already asks `condition_is_total`. The
same type should replace its answer.

## The mechanism

`verin_core_functions::border` extends `generator_guards`, which compares
what two lists of values need in order to be defined.

```rust
keeping(ctx, arguments, |ctx, mut input| {
    let matrix = input.open(ctx, 0)?;        // the value; its guards stay in `input`
    let result = compute(ctx, matrix)?;
    input.attach(ctx, result)                // the only way to make an `Answer`
})
```

- `Input` holds the domain of all arguments from the start, also of those the
  operation never opens. Its fields are private and only `keeping` makes one.
- `Answer` is the only result `keeping` accepts, and only
  `Input::attach` and `Input::attach_all` make one. Both consume the `Input`.
  Forgetting the conditions doesn't compile.
- `require` adds conditions of the method, such as a nonzero pivot.
- `redescribe` replaces the recorded values by parts with the same domain
  (a fraction's generators, and its divisors as conditions), so that `cancel`
  and `factor` say `x ≠ 1` instead of repeating it in another form. It is the
  one step that is believed. It takes the reason as an argument, and searching
  for it lists everything to review.
- Certificates get `answer.value()`, the guarded result, so that a checker
  sees what the caller gets.
- Explicit matrices are compared entry by entry. Their heads have the property
  `defined_by_entries`, which only this module reads.

What the types can't exclude: a handle copied out of `arguments()` can be
computed with freely (the domain is still attached at the end), `redescribe`
can be wrong, and an operation registered without `keeping` is as before. The
step that would close the last gap is a registration that takes only
`fn(&Ctx, Input) -> Answer`, with a named exception for answers that can't
carry a condition. That changes every area, so it is an open choice below.

### Converted

`factor`, `together`, `gcd`, `resultant`, `discriminant`, `pseudo_remainder`,
`subresultants`, `groebner_basis`, `reduce`, `echelon_form`, and
`matrix_power` run inside `keeping`. `expand`, `cancel`, and `apart` already
attached the right conditions and weren't changed.

`row_space`, `column_space`, `eigenvectors`, symbolic `eigenvalues`, and
`contains` split cases or are sequences, where the conditions are needed
before there is a result. They now call `keep_entry_domains`, which is right
but can be forgotten.

Sums, products, limits, and series run inside `keeping` too. `bind` names the
variable that an operation binds, whose conditions say nothing about the
result. `needed_unless` states a condition only where the value is used, as
for the terms of a range that may be empty. No sum is known to have lost a
condition: there the types only protect. Limits and series had lost the domain
of parameters, in `1/x + 1/y` at infinity and in `1 + x⁹/y` up to `x⁵`.

The parts of a decomposition (`decomposition.factor`, `eigenvector_matrix`,
`jordan.p`) and the evidence that a limit doesn't exist (`no_limit.left`) exist
where the whole result does, and say so.

## Checking the domain

The matrix checkers compared values at points where the result's guards hold
and skipped every other point, so a lost condition passed. `matrices/domain.rs`
now goes to the other points on purpose: it takes each divisor, each argument
of a logarithm, and each excluded value in the input, moves one symbol to the
value where it vanishes, and evaluates both sides there with boxes. A result
with a value where the input has none is refuted, with the point.

- It shares no code with the mechanism above.
- It finds zeros of expressions affine in some symbol. `1/(x² − 2)` isn't
  tested, and finding no point proves nothing.
- `pivot_columns` has a bare list as its answer and can't be checked.
- The certificates of `echelon_form`, `matrix_power`, `cofactor`,
  `cofactor_matrix`, `adjugate`, and `linear_solve` used to contain the result
  without its conditions. They now contain the guarded result: the claim says
  what the caller got. Stored certificates with a bare result whose input has
  a pole are now refuted, and rightly so.
- The checker of `subresultants` refuted a right answer if one argument is 0
  and the other states a condition for a part that canceled. It now gives no
  verdict there. A result that lost such a condition isn't proved.

## The generic test

`crates/verin/tests/verin/lost_conditions.rs` goes through every declared
operation, builds arguments from its signature, and puts a value that doesn't
exist at `y = 0` into each place that can hold an expression: `1/y` and
`log(y)`, alone, in a sum, in a polynomial that is identically 1, and in
matrices and vectors, and the conditions `y⁻² < 0`, `0 ∈ {0, 1/y}`, and
`1/y ≠ 0`. It substitutes `y = 0` into the result. A value there is a lost
condition.

A new operation is covered as soon as it is declared. Three lists allow
exceptions, each with its reason: results defined more widely on purpose
(`entry`, `substitute`, `solution_values`), answers without room for a
condition (`degree`, `always`), and operations that it can't reach (`is_prime`
takes an integer). An entry that isn't needed fails the test.

Operations that read a result of another one (a factor, a part of a
transform, a solution) are called by hand in the table `WRITTEN`, on objects
listed in `OBJECTS`. An entry added to the first list is a finding, not a
formality. The readers of a solution are there because
`solution_definedness` states the domain of the equations separately.

The test only sees poles at one point and short inputs. It can't tell when a
result is a call whose domain isn't known, and counts that as not compared. It is marked slow, as the test over all
functions in `definedness.rs`.

## Open choices

1. **Should `entry`, `row`, and `column` keep the other entries'
   conditions?** `entry(0, 1)` of `[[1/x, 2]]` gives 2. A call is defined
   where its arguments are, so the strict answer is `2  (x ≠ 0)`.
   Recommendation: keep the plain 2 and say so in the documentation.
   A matrix is a container that the caller wrote, and reading one entry
   makes no claim about the others.
   Changing it would put conditions on every entry that is read in a loop.
2. **What should a bare answer do when the input isn't defined everywhere?**
   This concerns `degree`, `is_in_ideal`, `is_zero_dimensional`,
   `is_invertible`, `is_diagonalizable`, and `pivot_columns`. They can
   answer where the input is defined, refuse, or return an expression that
   can carry a condition.
   Recommendation: `Unknown` for the truth values that have it, and the
   existing [proposal](pivot-columns-conditions-proposal.md) for
   `pivot_columns`. `degree` describes the written polynomial and can stay.
3. **Should registration take only operations of the form
   `fn(&Ctx, Input) -> Answer`?** Then no operation could forget, and the
   exceptions would be written where they are registered.
   Recommendation: yes, area by area.
4. **Should the readers of a solution state where the equations are defined?**
   `solution_values` of `x/y = 1/y` gives `[[1]]`, and `y ≠ 0` only comes from
   `solution_definedness`.
   Recommendation: keep the plain values and say so in their documentation.
5. **Should `linear_solve` answer conditionally for
   `[[1], [1]]·v = [[x], [1]]`?** It has a solution only at `x = 1`.
   No condition is lost today, so this is a question of scope.
   Recommendation: leave it as it is.

## Limits

- Operations marked open in the tables above can still lose a condition. So
  can callers of `verin_core_functions::decide`.
- A condition that mentions a binder's own variable is handled in
  `conditions` and the kernel, not here.
