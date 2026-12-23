# Exact matrix decompositions

Use `A.decomposition(kind)` on an explicit matrix. Each kind returns a named
result; unpacking follows the order of the factors described below.
Python `d.kind`, Rust `Ctx::decomposition_kind_of`, and C
`verin_decomposition_kind_of` report the selected kind without observing or
choosing a case. Pivoting and the side of a polar decomposition do not
change the reported kind.
`d.solve(b)` solves the original system using the retained factors instead of
recomputing the decomposition. It uses the matrix solver's conventions for
inconsistent systems and families of solutions.

`A.norm(p=2)` does not need a decomposition result. It uses the greatest
Gram eigenvalue directly for rational matrices and handles diagonal
matrices and matrices with one or two rows or columns, including finite
symbolic or complex entries. With two axes it uses the larger eigenvalue
of the 2×2 Hermitian Gram matrix; no ordering of symbolic roots is required.

## Parameters and conditions

When the rank depends on a parameter, `A.rank()` returns a scalar
`Piecewise`. `A.null_space()`, `A.row_space()`, `A.column_space()`,
`A.row_reduce()`, and the supported symbolic factorizations retain guarded
alternatives. Each subspace has a list of standard-frame `Vector`s as its
`.basis`, a `.dimension`, and a condition-valued `.contains(v)`. The row
space and null space use the column count as ambient dimension; the column
space uses the row count. `A.row(i)` and `A.column(j)` also return `Vector`s,
with indices starting at zero. For example, with
`A = Matrix([[x, 0]])`, `A.null_space().when(x.equal_to(0)).basis` has two
vectors, and `A.null_space().generic` has one vector and condition `x ≠ 0`.
Use `.cases` to enumerate the alternatives. A plain factor or basis accessor
raises a shape error if the alternatives are not resolved. A known nonzero
pivot takes priority over a split in row reduction.

For abstract matrix expressions, `A.is_invertible()` can use known shapes
without materializing entries. A square product that factors through a
strictly smaller space is singular; requesting its inverse raises the
singularity diagnostic. A square shape alone leaves invertibility unknown.

Rank, LU, LDL, Cholesky, QR, and Hessenberg have symbolic elimination paths.
Cholesky retains positive definiteness as a requirement, not an extra
factorization. Symbolic orthogonal factorizations use the adjoint; their
normalization leaves exact square roots outside the elimination. Symbolic
Schur handles upper and lower triangular finite input; symbolic SVD and polar handle
rectangular diagonal input, including zero entries and changes in singular
value order.

Symbolic eigenspaces are available for triangular and quadratic-characteristic
matrices: eigenvalue collisions and changes in eigenspace dimension are tested
separately. Eigen decompositions use their basis where it spans the matrix;
Jordan also constructs a chain for a defective two-by-two matrix. If no
supported exact representation covers the requested cases, the factorization
stays deferred instead of silently giving a generic one. Use `.when(condition)`
to specialize it, for example to integer entries for Smith or Hermite forms.

## LU

`P, L, U = A.decomposition("lu")` gives `A = P·L·U`. `P` is a row
permutation, `L` is square unit lower triangular, and `U` is upper
trapezoidal, so rectangular rational matrices are supported. Pivoting is
`"partial"` by default: at each step take a greatest-magnitude entry in
the current column. `"none"` keeps the row order and raises if a zero pivot
would require a swap. `"full"` chooses a greatest-magnitude entry in the
remaining submatrix; `"rook"` alternates row and column maxima until an
entry is maximal in both. These two modes return `P, L, U, Q`, with
`A = P·L·U·Q`. Ties leave the current candidate in place. `P`, `L`, and
`U` are also available as `permutation`, `lower`, and `upper`.

## LDL

`L, D = A.decomposition("ldl")` gives `A = L·D·Lᵀ` for a symmetric
rational matrix. `L` is unit lower triangular and `D` is diagonal. The
default `pivoting="none"` leaves the order unchanged and raises if a zero
diagonal pivot has nonzero couplings below it. `pivoting="full"` returns
`P, L, D` with `A = P·L·D·Lᵀ·Pᵀ`. Elimination chooses a nonzero diagonal
pivot if one exists; if the remaining diagonal is zero but there is a
nonzero off-diagonal entry, it uses that pair as an invertible 2×2 block
in `D`. All arithmetic, including pivot comparisons, is exact.

## Rank

`C, F = A.decomposition("rank")` has `A = C·F`. `C` consists of the
original pivot columns in order, so its width is the exact rank. The rows
of `F` are the corresponding nonzero rows of reduced row echelon form;
its pivot columns form an identity. The zero matrix has zero inner
factor dimension, not a dummy zero column.

## QR

`Q, R = A.decomposition("qr")` has `A = Q·R`, with orthonormal columns
of `Q` and upper trapezoidal `R`. For an m×n matrix, the reduced default
uses `min(m,n)` columns of `Q`, while `full=True` uses m. The diagonal of
`R` is positive wherever nonzero. A missing basis direction is supplied
by the first standard coordinate vector whose orthogonal residual is
nonzero. `pivoting="column"` takes a largest squared residual at each step
and returns `Q, R, P`, with `A·P = Q·R`. The default `pivoting="none"`
keeps the original column order. `Q` and `R` are also `orthogonal` and
`upper`. Orthogonalization itself uses rationals only; the final column
and row scalings retain exact square roots.

## Cholesky

`(L,) = A.decomposition("cholesky")` has `A = L·Lᵀ`, with `L` lower
triangular and its diagonal positive. The input must be symmetric positive
definite. Positive rational LDL scales are square-rooted exactly.
`pivoting="none"` is the default; the full symmetric pivot variant returns
`P, L` with `A = P·L·Lᵀ·Pᵀ`.

## Smith

`U, S, V = A.decomposition("smith")` gives `U·A·V = S` for an integer
matrix of any supported shape. `U` and `V` are unimodular. `S` is diagonal;
its nonzero entries are positive, precede the zeros, and each divides the
next. Elimination uses integer row and column transformations. A pivot
is final only when it divides the entire remaining submatrix.

## Hermite

`U, H = A.decomposition("hermite")` gives the **row** Hermite form
`U·A = H`. `U` is unimodular. The nonzero rows precede the zero rows,
pivots are positive and advance strictly to the right, and each entry
above a pivot is reduced into `[0, pivot)`. The input must have integer
entries. As with Smith, `d.solve(b)` solves the original linear system
over the ordinary scalar domain; it does not require the unknown to be
integer-valued.

## Hessenberg and Schur

`Q, H = A.decomposition("hessenberg")` gives `A = Q·H·Qᵀ` for a square
rational matrix, with orthogonal `Q` and `H` zero below the first
subdiagonal. Already Hessenberg input has `Q = I`. Otherwise the first
Krylov chain starts at the first coordinate vector. At a breakdown the
first coordinate vector with a nonzero orthogonal residual starts the
next chain. The similarity is computed over rationals with deferred
positive square roots for normalization, so nonzero subdiagonal entries
are positive.

`Q, T = A.decomposition("schur")` gives `A = Q·T·Qᴴ`. The default is
complex Schur: `Q` is unitary and `T` upper triangular. With `over=Reals`,
`Q` is real orthogonal and `T` is block upper triangular, with one-by-one
real eigenvalue blocks and two-by-two real blocks for conjugate pairs.
The basis follows the exact generalized eigenvector flag, taking real and
imaginary parts together in the real form. Positive lengths normalize its
orthogonal residuals. Already upper triangular input has `Q = I`.
For a symmetric matrix, distinct eigenspaces are orthogonal already;
only each eigenspace needs orthonormalizing, and `T` is diagonal. No
numerical Schur iteration or rounding is used.

## Singular value and polar decompositions

`U, S, V = A.decomposition("svd")` gives `A = U·S·Vᵀ`, with nonnegative
singular values on `S` in descending order and orthonormal columns of `U`
and `V`. For m×n input and k=min(m,n), the reduced factors have shapes
m×k, k×k, and n×k. With `full=True` they have shapes m×m, m×n, and n×n.
In general the positive singular vectors start from eigenspaces of the
smaller Gram matrix. If an exact LDL decomposition proves that `A` is
positive definite, its positive eigenvalues and orthonormal eigenvectors
supply the singular values and both bases directly. Repeated eigenspaces
are orthogonalized in the corresponding
exact number field; zero singular spaces are completed from the kernels.
The square roots are retained exactly, including roots of algebraic
numbers. A result that cannot be represented exactly stays unevaluated.

`U, P = A.decomposition("polar")` gives `A = U·P` (default `side="right"`)
or `A = P·U` (`side="left"`). `P` is the positive semidefinite square root
of the corresponding Gram matrix. `U` is the canonical partial isometry,
zero on the right kernel of `A`; in particular the zero matrix has `U = 0`.
The same singular directions produce both sides, and no arbitrary basis of
zero singular vectors enters either factor. For certified positive definite
input the result on either side is `U = I, P = A`.

SVD solves in the coordinates of the two singular bases. A reduced tall
SVD checks that the right side lies in the range of `U`; a reduced wide SVD
retains the free directions omitted from `V`. The two polar solves use
`U` and `P` separately, projecting with the adjoint of the partial isometry
where needed. None of these solves rebuilds `A` or substitutes a
least-squares answer for an inconsistent system.

## Maintainer decisions (2026-12-22; revisable)

The maintainer accepted these factor layouts: rook LU unpacks `P, L, U, Q`;
full-pivot LDL unpacks `P, L, D`; full-pivot Cholesky unpacks `P, L`.

The decomposition classes share the `MatrixDecomposition` base:
`EigenDecomposition`, `JordanDecomposition`, `LUDecomposition`,
`LDLDecomposition`, `RankDecomposition`, `QRDecomposition`,
`CholeskyDecomposition`, `SmithDecomposition`, and `HermiteDecomposition`.
Python uses slicing, `len()`, factor properties, and `d.solve(b)`; Rust and C
use these corresponding names:

| Rust (`Ctx`) | C |
| --- | --- |
| `sequence_prefix` | `verin_sequence_prefix` |
| `sequence_len` | `verin_sequence_len` |
| `jordan_p` | `verin_jordan_p` |
| `jordan_j` | `verin_jordan_j` |
| `decomposition_factor` | `verin_decomposition_factor` |
| `decomposition_solve` | `verin_decomposition_solve` |
