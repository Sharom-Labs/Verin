# Exact spectra of rational matrices

For an explicit square matrix of integers or rationals, `A.eigenvalues()`
returns a `MathSequence`. A term is an exact algebraic value; values repeat
according to their algebraic multiplicity. `len(levels)` needs a known finite
sequence; it raises rather than attempting to enumerate an infinite sequence. For example, `Matrix([[2, 1], [0, 2]]).eigenvalues()[:2]` returns two
exact integers, both equal to 2.
`over=Reals` retains real eigenvalues, while `over=Complexes` retains all
of them. The default ascending value order requires that the eigenvalues
selected by the filters be real. For a nonreal selection, choose
`by="magnitude"`, `"real_part"`, or
`"imaginary_part"`. `ordered="descending"` reverses the selected order;
`nearest=z` instead orders by distance from `z` and cannot be combined with
`by` or `ordered`. `within=` accepts a real `Interval` or a
`ComplexInterval` rectangle, including open sides. Membership is tested
exactly, without rounding an eigenvalue onto or across a boundary.
`levels.minimum()` and `levels.maximum()` use value order regardless of the
sequence's presentation order; pass `by=` to compare another exact score.
Both preserve the original `over=` and `within=` filters and raise on an
empty selection.

The characteristic polynomial is computed over the rationals and factored
before roots are observed. For real-value order, the factor root lists are
merged incrementally, constructing only the embeddings needed for the prefix
and avoiding complex isolation when requesting real roots. The root engine can
isolate multiple real roots of a factor together; prefix selection does not
require materializing the full eigenvalue list.
Other orders may have to compare the scores of all the distinct roots. A
score comparison or membership decision that cannot be proved raises rather
than guesses. The factor catalog and exact embeddings are retained in the
workspace under the matrix's interned identity, separately from sequence
orders and the optional result cache. Changing working precision or rounding
does not discard this exact spectrum: eigenspaces, eigen decompositions, and
Jordan decompositions can still reuse the observed factors and embeddings.

Triangular symbolic matrices and symbolic 2×2 matrices also share an
exact root list with `eigenvectors()` and the eigen and Jordan decompositions.
For example, a symbolic upper entry of a triangular matrix does not change
its eigenvalues. If an ordering or filter depends on parameters and cannot be
proved, observing the ordered sequence raises rather than choosing a branch.
Without a filter, the length of the sequence does not depend on ordering.

`A.eigenvectors()` gives one `Eigenspace` per distinct eigenvalue. It states
both the root's `algebraic_multiplicity` and the `dimension` of its null space.
The basis is a list of exact vectors. `A.is_diagonalizable()` reports
whether an eigenbasis exists over the complex numbers. Outside the
exact-rational slice it can prove, for example, that a symbolic 2×2 matrix
with nonzero discriminant has an eigenbasis, or that one with zero
discriminant and a provably nonzero off-diagonal entry does not. For a
triangular 3×3 matrix with a proved double root and a distinct simple root,
it tests whether the double root has a two-dimensional eigenspace. For
small finite symbolic matrices it can also prove diagonalizability when
A² = A or A² = c·I with c nonzero, and disprove it when A² = 0 and A is
provably nonzero. It returns unknown when the available facts do not
settle the question.
`A.decomposition("eigen")` unpacks as `V, D`, with
A·V = V·D. A proved shortage of independent eigenvectors raises
`NotDiagonalizableError`. For defective matrices use `P, J = A.decomposition("jordan")`;
then A·P = P·J and the Jordan blocks have ones on the superdiagonal.
The two decompositions also accept `over=Reals` where their forms exist over
that field. Use `d.solve(b)` to solve with the computed
factors and the existing matrix-system solver. Other decomposition kinds
and algorithm choices are outside this slice. A finite rational matrix
needs no boundary conditions; `given=` is not inferred or silently ignored.

For an irreducible characteristic factor `p`, elimination takes place in
`Q[t]/(p)`, not on approximate eigenvalues. Each basis vector is evaluated at
each indexed root of `p`, so conjugate eigenvalues share the same elimination.
Jordan chains are built from kernels of successive powers of `A - tI`, in
descending chain length. At each length, a chain is kept only if its bottom
extends the span of the bottoms already kept. Independence of these bottoms
implies independence of all the chain vectors; the engine checks the chain
relations in the residue field before evaluating any embedding. No separate
spectral certificate checker is installed for these operations, so the results
do not expose an `evidence` attribute.

## Minimal polynomials

`A.minimal_polynomial(t)` returns the monic expression of least degree
annihilating an exact rational matrix: each irreducible characteristic
factor occurs to the size of its largest Jordan block. For explicit 1×1
and 2×2 matrices whose entries are rationals or finite scalar symbols,
choose `t` distinct from the entry symbols. A symbolic 2×2 matrix has the
linear polynomial precisely on the scalar-matrix case and its characteristic
polynomial otherwise. When neither case can be ruled out, the expression is
`Piecewise`, so specializing the parameters also specializes the degree.

For a matrix in a declared finite field, `A.minimal_polynomial(t)` returns
a scoped polynomial over that field. It finds the first exact linear
dependence of I, A, A², … in the field arithmetic. Unlike the characteristic
polynomial, its degree can be smaller than the matrix order.

A declared integer, rational, real or complex entry domain is also kept
in the scoped minimal polynomial when all entries are exact rationals.
Extending the coefficient field in characteristic zero does not change
which matrix powers are linearly independent.

For symbolic matrices of order three through eight, the same degree-change
logic applies when exact entry arithmetic proves A² = A or A² = c·I. The
exhibited quadratic is minimal unless the matrix is scalar. Undecided
relations outside this fragment do not produce a generic polynomial.
