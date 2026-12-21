"""Exact corpus matrices and dimension lifts preserving their known answers.

The untranslated data from the local SymPy test suite are small numeric
fixtures, credited in the measurement note (BSD, LICENSES/SymPy.txt).
The corpus inputs are read from their existing benchmark programs.
"""

from functools import partial
from random import Random

from mathematica_inputs import wolfram_matrix
from mathematica_matrix_sweeps import matrix_setup, matrix_text
from mathematica_workloads import rust_table, six

# Matrix fixtures: test_solvers.py::test_LUsolve,
# test_subspaces.py::test_nullspace_one and test_eigen.py::test_eigenvals.
LU = [[2, 3, 5], [3, 6, 2], [8, 3, 6]]
KERNEL = [[1, 2, 0, 2, 5], [-2, -5, 1, -1, -8], [0, -3, 3, 4, 1], [3, 6, 0, -7, 2]]
SPECTRUM = [[0, 1, 1], [1, 0, 0], [1, 1, 1]]


def blocks(seed, copies, shift=0):
    """Direct sum. Optional successive diagonal shifts avoid identical spectra."""
    h, w = len(seed), len(seed[0])
    out = [[0] * (copies * w) for _ in range(copies * h)]
    for k in range(copies):
        for i, row in enumerate(seed):
            out[k*h+i][k*w:(k+1)*w] = [a + (k*shift if i == j else 0) for j, a in enumerate(row)]
    return out


def mix(a, *, similarity):
    """Densify through invertible integer shears, not by adding noise."""
    h, w = len(a), len(a[0])
    rng = Random(7733 + h + 31*w)
    for _ in range(5*h):
        i, j = rng.sample(range(h), 2)
        a[i] = [x+y for x, y in zip(a[i], a[j])]
        if similarity:
            # (I+E_ij) A (I-E_ij) keeps the spectrum.
            for row in a:
                row[j] -= row[i]
    if not similarity:
        for _ in range(5*w):
            i, j = rng.sample(range(w), 2)
            for row in a:
                row[i] -= row[j]
    return a


def solve(n, *, corpus):
    seed = rust_table('matrix_solve.rs', 'BIG') if corpus else LU
    copies = n // len(seed)
    a = blocks(seed, copies)
    if copies > 1:
        mix(a, similarity=False)
    # At the original LU seed, this is the exact rhs in test_LUsolve.
    truth = [3, 7, 5] * copies if not corpus else [1] * n
    rhs = matrix_text([[sum(aij*xj for aij, xj in zip(row, truth))] for row in a])
    m, setup = matrix_setup(a)
    return dict(verin=dict(operation='linear_solve', matrix=m, right_side=rhs),
                setup=setup+f'b = {wolfram_matrix(rhs)};', body='LinearSolve[m,b]',
                check='matrix_solve_exact', known_solution=wolfram_matrix(matrix_text([[x] for x in truth])))


def subspaces(n, *, corpus, nullspace):
    # At x = 0, suite B is an arithmetic progression along each row.
    seed = [[int(cell.removeprefix('x + ')) for cell in row] for row in six('b')] if corpus else KERNEL
    copies = n // len(seed[0])
    a = blocks(seed, copies)
    if copies > 1:
        mix(a, similarity=False)
    rank = (2 if corpus else 3) * copies
    m, setup = matrix_setup(a)
    if nullspace:
        return dict(verin=dict(operation='null_space', matrix=m), setup=setup+f'nullity = {n-rank};',
                    body='NullSpace[m]', check='matrix_null_space_exact')
    return dict(verin=dict(operation='matrix_rank', matrix=m), setup=setup+f'expected = {rank};',
                body='MatrixRank[m]', check='matrix_rank_exact')


def spectrum(n, *, corpus, charpoly):
    seed = [[3 if cell == '1 + x' else -1 for cell in row] for row in six('a')] if corpus else SPECTRUM
    roots = [0, 0, 0, 0, 6, 12] if corpus else [-1, 0, 2]
    copies = n // len(seed)
    shift = 13 if corpus else 4
    a = blocks(seed, copies, shift)
    if copies > 1:
        mix(a, similarity=True)
    roots = sorted(x + k*shift for k in range(copies) for x in roots)
    m, setup = matrix_setup(a)
    setup += 'expected = {' + ','.join(map(str, roots)) + '};'
    return dict(verin=dict(operation='characteristic_polynomial' if charpoly else 'matrix_spectrum',
                           matrix=m, variables=['x']), setup=setup,
                body='(-1)^Length[m] CharacteristicPolynomial[m,x]' if charpoly else 'Eigenvalues[m]',
                check='matrix_charpoly_exact' if charpoly else 'matrix_spectrum_exact')


# test_eigen.py::test_eigenvals_7x7 (marked slow upstream).
ALGEBRAIC = [
    [1, 1, 0, 1, -1, 0, 1],
    [0, 2, 1, 0, 1, -1, 0],
    [1, 0, 1, 1, 0, 1, -1],
    [1, -1, 0, 0, 1, 0, 1],
    [0, 1, 1, -1, 1, 1, 0],
    [1, 0, -1, 1, 0, 1, 1],
    [0, 1, 0, 1, -1, 0, 2],
]


def algebraic_spectrum(n):
    copies = n // len(ALGEBRAIC)
    a = blocks(ALGEBRAIC, copies, shift=5)
    if copies > 1:
        mix(a, similarity=True)
    m, setup = matrix_setup(a)
    # The seed polynomial is (x-1)(x-2) times the quintic below.
    # Construct the witness independently of the measured Eigenvalues call.
    root_polynomial = 'z^5-5z^4+8z^3-7z^2+14z-26'
    setup += ('expected = Flatten[Table[Join[{1+5k,2+5k}, '
              f'Table[Root[Function[z, {root_polynomial}], j]+5k, {{j,5}}]],'
              f'{{k,0,{copies-1}}}]];')
    witness = (f'expected = Join @@ Table[Join[{{1+5k,2+5k}}, '
               f'Table[{{Expand[({root_polynomial}) /. z -> verinRootVariable - 5k], j}}, {{j,0,4}}]],'
               f'{{k,0,{copies-1}}}];')
    return dict(verin=dict(operation='matrix_spectrum', matrix=m, variables=['x']),
                setup=setup, body='Eigenvalues[m]', check='matrix_algebraic_spectrum',
                root_fibre_witness=witness)



# Keep the source and previously measured points, then increase in steps
# of about 1.4× (in whole seed blocks). This lets a reference run bracket
# a wall-time target without requiring the largest Verin point to finish.


REAL_MATRIX_SWEEPS = {
    'suite_lu_solve': (partial(solve, corpus=False), [3, 30, 72, 108, 156, 222, 315, 450, 630, 720, 900, 960, 1200, 1440, 2016], 'SymPy LU test and exact dense lifts'),
    'corpus_lu_solve': (partial(solve, corpus=True), [10, 40, 100, 140, 200, 280, 400, 560, 660, 800], 'matrix-solve corpus BIG and exact dense lifts'),
    'suite_nullspace': (partial(subspaces, corpus=False, nullspace=True), [5, 40, 100, 140, 200, 280, 300, 325, 400, 560, 800], 'SymPy null space test and rectangular lifts'),
    'corpus_nullspace': (partial(subspaces, corpus=True, nullspace=True), [6, 36, 72, 108, 150, 216, 300, 420, 600, 840], 'null space of corpus B at x=0 and square lifts'),
    'suite_rank': (partial(subspaces, corpus=False, nullspace=False), [5, 40, 100, 140, 200, 280, 400, 560, 800], 'rank of the SymPy null space test and rectangular lifts'),
    'corpus_rank': (partial(subspaces, corpus=True, nullspace=False), [6, 36, 72, 108, 150, 216, 300, 420, 450, 480, 600, 840], 'rank of corpus B at x=0 and square lifts'),
    'suite_charpoly': (partial(spectrum, corpus=False, charpoly=True), [3, 15, 30, 42, 60, 84, 120, 168, 240], 'characteristic polynomial of the SymPy eigenvalue test and dense lifts'),
    'corpus_charpoly': (partial(spectrum, corpus=True, charpoly=True), [6, 18, 36, 54, 78, 108, 150, 210, 300], 'characteristic polynomial of corpus A at x=2 and dense lifts'),
    'suite_algebraic_eigenvalues': (algebraic_spectrum, [7, 14, 28, 42, 56, 84, 105, 119, 140, 168, 189, 210], 'SymPy 7×7 exact eigenvalue test and dense lifts with algebraic roots'),
    'suite_eigenvalues': (partial(spectrum, corpus=False, charpoly=False), [3, 12, 24, 36, 51, 72, 102, 117, 144, 204], 'SymPy eigenvalue test and dense lifts'),
    'corpus_eigenvalues': (partial(spectrum, corpus=True, charpoly=False), [6, 12, 24, 36, 54, 78, 108, 150, 210], 'eigenvalues of corpus A at x=2 and dense lifts'),
}
