# Exact matrix decompositions

Use `A.decomposition(kind)` on an explicit matrix. Each kind returns a named
result; unpacking follows the order of the factors described below.
`d.solve(b)` solves the original system using the retained factors instead of
recomputing the decomposition. It uses the matrix solver's conventions for
inconsistent systems and families of solutions.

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
