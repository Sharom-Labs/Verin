# Keeping conditions

**Status (2026-12-31): written, not compiled or run.** The table was made by
reading the code. Names are internal; nothing here changes a public name.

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
settle it. The state is that of the code before this branch's second commit;
[the next section](#the-mechanism) lists what was converted since.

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
