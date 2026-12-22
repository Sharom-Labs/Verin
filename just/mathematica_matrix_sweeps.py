"""Exact matrix size sweeps with independently checked answers."""
from fractions import Fraction
from functools import partial
from json import dumps
from random import Random

from mathematica_inputs import wolfram_matrix
from mathematica_verin import to_wolfram


def dense(n, seed):
    rng = Random(seed)
    return [[(12*n if i == j else rng.randint(-8, 8)) for j in range(n)] for i in range(n)]


def exact_solve(n):
    rng = Random(3011 + n)
    a = dense(n, 1277 + n)
    b = [[rng.randrange(-23, 24) for _ in range(3)] for _ in range(n)]
    return a, b


def deficient(n):
    # Independent leading rows and dependent trailing rows without zero rows.
    rank = n*3//4
    rng = Random(211 + n)
    a = [row + [rng.randint(-8, 8) for _ in range(n-rank)] for row in dense(rank, 1279+n)]
    return a + [[x + 2*y for x,y in zip(a[i], a[i+1])] for i in range(n-rank)], rank


def spectrum(n):
    # A = H D H, H = I - 2 u u^T/(u^Tu). The distinct integer eigenvalues
    # provide an independent witness but never appear in the timed request.
    rng = Random(1559 + n)
    u = [rng.randrange(1, 24) for _ in range(n)]
    d = list(range(-n//2, -n//2+n))
    norm = sum(x*x for x in u)
    alpha = Fraction(2, norm)
    weighted = sum(x*x*y for x,y in zip(u,d))
    a = [[Fraction(d[i] if i == j else 0) + alpha*u[i]*u[j]*(alpha*weighted-d[i]-d[j])
          for j in range(n)] for i in range(n)]
    return a, d


def matrix_text(a):
    return [[str(x) for x in row] for row in a]


def matrix_setup(a):
    m = matrix_text(a)
    return m, f'm = {wolfram_matrix(m)}; '


def square_case(n, *, kind):
    a = dense(n, 1283 + n)
    m, setup = matrix_setup(a)
    return dict(verin=dict(operation=kind, matrix=m), setup=setup,
                body={'determinant': 'Det[m]', 'inverse': 'Inverse[m]'}[kind],
                check='matrix_' + kind + '_exact')


def solve_case(n):
    a, b = exact_solve(n)
    m, setup = matrix_setup(a)
    rhs = matrix_text(b)
    return dict(verin=dict(operation='linear_solve', matrix=m, right_side=rhs),
                setup=setup+f'b = {wolfram_matrix(rhs)};', body='LinearSolve[m,b]', check='matrix_solve_exact')


def rank_case(n):
    a, rank = deficient(n)
    m, setup = matrix_setup(a)
    return dict(verin=dict(operation='matrix_rank', matrix=m), setup=setup+f'expected = {rank};',
                body='MatrixRank[m]', check='matrix_rank_exact')


def nullspace_case(n):
    a, rank = deficient(n)
    m, setup = matrix_setup(a)
    return dict(verin=dict(operation='null_space', matrix=m), setup=setup+f'nullity = {n-rank};',
                body='NullSpace[m]', check='matrix_null_space_exact')


def spectra_case(n, *, with_roots):
    a, roots = spectrum(n)
    m, setup = matrix_setup(a)
    setup += 'expected = {' + ','.join(map(str, roots)) + '};'
    return dict(verin=dict(operation='matrix_spectrum' if with_roots else 'characteristic_polynomial',
                           matrix=m, variables=['x']), setup=setup,
                body='Eigenvalues[m]' if with_roots else 'CharacteristicPolynomial[m,x]',
                check='matrix_spectrum_exact' if with_roots else 'matrix_charpoly_exact')


def eigenvalues_case(n):
    return spectra_case(n, with_roots=True)


def charpoly_case(n):
    return spectra_case(n, with_roots=False)


def decomposition_case(n, kind):
    # A symmetric rational matrix with a known simple spectrum and no
    # supplied vectors. Squaring in the singular factorization remains exact.
    a, roots = spectrum(n)
    # Avoid zero and repeated singular values in this first scaling family.
    shift = n + 1
    for i in range(n):
        a[i][i] += shift
    m, setup = matrix_setup(a)
    setup += 'expected = {' + ','.join(str(r + shift) for r in roots) + '};'
    # The built-in Hessenberg and Schur routines are numerical on these
    # rational inputs. Use exact Wolfram Language constructions instead.
    # The symmetric Hessenberg reduction uses an exact Krylov basis;
    # check its dimension and the factor equations independently below.
    kinds = {
        'hessenberg': (
            'Module[{k, b, q, image, lengths, n = Length[m]}, '
            'k = NestList[m . # &, UnitVector[n,1], n-1]; '
            'b = Fold[Function[{basis,v}, Append[basis, Fold[Function[{w,u}, '
            'w - (w . u)/(u . u) u], v, basis]]], {}, k]; '
            'lengths = Sqrt[# . #] & /@ b; '
            'If[MemberQ[lengths,0], Return[$Failed]]; '
            'q = MapThread[#1/#2 &, {b,lengths}]; image = m . Transpose[b]; '
            '{Transpose[q], Table[(b[[i]] . image[[All,j]])/(lengths[[i]] lengths[[j]]), '
            '{i,n},{j,n}]}]'),
        'schur': ('With[{e = Eigensystem[m]}, '
                  '{Transpose[Normalize /@ e[[2]]], DiagonalMatrix[e[[1]]]}]'),
        'svd': 'SingularValueDecomposition[m]',
        'polar': ('With[{d = SingularValueDecomposition[m]}, '
                  '{d[[1]] . ConjugateTranspose[d[[3]]], d[[3]] . d[[2]] . ConjugateTranspose[d[[3]]]}]'),
    }
    return dict(verin=dict(operation='matrix_decomposition', matrix=m, kind=kind), setup=setup,
                body=kinds[kind], check='matrix_decomposition_' + kind)


def orthogonal_case(k):
    return partial(decomposition_case, kind=k)


MATRIX_SWEEPS = {
    'matrix_determinant_exact': (partial(square_case, kind='determinant'), [16, 32, 64], 'exact dense integer determinant'),
    'matrix_inverse_exact': (partial(square_case, kind='inverse'), [16, 32, 64], 'exact dense integer inverse'),
    'matrix_solve_exact': (solve_case, [16, 32, 64, 96], 'exact dense solve with three right-hand sides'),
    'matrix_rank_exact': (rank_case, [16, 32, 64, 96], 'exact dense rank with one quarter of rows dependent'),
    'matrix_null_space_exact': (nullspace_case, [16, 32, 64, 96], 'exact null space of a dense deficient matrix'),
    'matrix_spectrum_exact': (eigenvalues_case, [8, 12, 16, 24], 'exact eigenvalue multiset of a dense rational symmetric matrix'),
    'matrix_charpoly_exact': (charpoly_case, [12, 20, 28, 36], 'characteristic polynomial of a dense rational symmetric matrix'),
    **{'matrix_decomposition_' + kind: (orthogonal_case(kind), [4, 8, 12],
       'exact ' + kind + ' of a dense rational symmetric matrix')
       for kind in ('hessenberg', 'schur', 'svd', 'polar')},
}


EXACT_MATRIX_CHECKS = {
    'matrix_determinant_exact': 'IntegerQ[c] && c === r',
    'matrix_inverse_exact': 'c === r && m . c === IdentityMatrix[Length[m]]',
    'matrix_solve_exact': (
        'Dimensions[c] === Dimensions[b] && Dimensions[r] === Dimensions[b] && '
        'c === r && m . c === b'),
    'matrix_rank_exact': 'r === expected && c === expected',
    'matrix_null_space_exact': (
        'Length[c] === nullity && Length[r] === nullity && '
        'AllTrue[c, MemberQ[{{Length[First[m]]}, {Length[First[m]],1}}, Dimensions[#]] &] && '
        'With[{v = Flatten /@ c}, MatrixRank[v] === nullity && MatrixRank[r] === nullity && '
        'm . Transpose[v] === ConstantArray[0,{Length[m],nullity}] && '
        'm . Transpose[r] === ConstantArray[0,{Length[m],nullity}]]'),
    'matrix_spectrum_exact': 'Sort[c] === expected && Sort[r] === expected',
    'matrix_charpoly_exact': (
        'With[{p = Times @@ ((x - #) & /@ expected)}, '
        'Together[Expand[c-p]] === 0 && Together[Expand[r-p]] === 0]'),
}


# Verify identities, exactness, factor shape and normalizations, not a
# particular sign convention for the columns. Both outputs are checked.
DECOMPOSITION_CHECKS = {
    'matrix_decomposition_hessenberg': (
        'unitary[z[[1]]] && zero[m . z[[1]] - z[[1]] . z[[2]]] && '
        'zero[z[[2]] - UpperTriangularize[z[[2]], -1]]'),
    'matrix_decomposition_schur': (
        'unitary[z[[1]]] && zero[m . z[[1]] - z[[1]] . z[[2]]] && '
        'zero[z[[2]] - UpperTriangularize[z[[2]]]]'),
    'matrix_decomposition_svd': (
        'unitary[z[[1]]] && unitary[z[[3]]] && '
        'zero[z[[1]] . z[[2]] . ConjugateTranspose[z[[3]]] - m] && '
        'zero[z[[2]] - DiagonalMatrix[Diagonal[z[[2]]]]] && '
        'Sort[RootReduce /@ Diagonal[z[[2]]]] === expected'),
    'matrix_decomposition_polar': (
        'unitary[z[[1]]] && zero[z[[1]] . z[[2]] - m] && '
        'zero[z[[2]] - ConjugateTranspose[z[[2]]]] && zero[z[[2]] - m]'),
}
EXACT_MATRIX_CHECKS.update({
    name: 'valid[c] && valid[r]' for name in DECOMPOSITION_CHECKS
})


# A full-rank reduction modulo a prime proves independence over Q.
# If a denominator or minor vanishes in that image, fall back to exact rank.
CHECK_BASIS = (
    'With[{p = 1000003}, '
    'TrueQ[Quiet[Check[MatrixRank[Map[Mod[Numerator[#] PowerMod[Denominator[#],-1,p],p] &, '
    'v,{2}], Modulus -> p] === nullity, False]]] || MatrixRank[v] === nullity]')
INDEPENDENT_CHECKS = {
    'matrix_rank_exact': 'c === expected',
    'matrix_null_space_exact': (
        'Length[c] === nullity && '
        'AllTrue[c, MemberQ[{{Length[First[m]]}, {Length[First[m]],1}}, Dimensions[#]] &] && '
        'With[{v = Flatten /@ c}, '
        'm . Transpose[v] === ConstantArray[0,{Length[m],nullity}] && ' + CHECK_BASIS + ']'),
    'matrix_spectrum_exact': 'Sort[c] === expected',
    'matrix_charpoly_exact': 'Together[Expand[c - (Times @@ ((x - #) & /@ expected))]] === 0',
}


def independent_check(kind, item, result):
    if kind == 'matrix_solve_exact' and 'known_solution' in item:
        return exact_check(kind, result, predicate=f'c === {item["known_solution"]}')
    if kind in INDEPENDENT_CHECKS:
        return exact_check(kind, result, predicate=INDEPENDENT_CHECKS[kind])
    return None


def exact_check(kind, result, *, predicate=None):
    """Check the full results; different exact null-space bases are allowed."""
    text = result['result']
    setup = ''
    if kind in DECOMPOSITION_CHECKS:
        value = '{' + ','.join(to_wolfram(part) for part in text.split('; ')) + '}'
        shape = 3 if kind.endswith('_svd') else 2
        setup = (
            'zero[e_] := AllTrue[Flatten[e], RootReduce[#] === 0 &]; '
            'unitary[q_] := zero[ConjugateTranspose[q] . q - IdentityMatrix[Length[m]]]; '
            f'valid[z_] := ListQ[z] && Length[z] === {shape} && '
            'Dimensions[z] === {Length[z], Length[m], Length[m]} && '
            'FreeQ[z, _Real] && ' + DECOMPOSITION_CHECKS[kind] + '; ')
    elif kind in ('matrix_null_space_exact', 'matrix_spectrum_exact'):
        value = '{' + ','.join(to_wolfram(part) for part in text.split('; ') if part) + '}'
    else:
        value = to_wolfram(text)
    if kind in DECOMPOSITION_CHECKS and predicate is None:
        return (setup + f'c = ToExpression[{dumps(value)}]; '
                'left = TrueQ[valid[c]]; right = TrueQ[valid[r]]; ok = left && right; '
                'detail = Which[ok, "exact matrix factors agree", '
                '!FreeQ[r, _Real], "Wolfram returned approximate factors", '
                '!left && !right, "neither factorization passed", '
                '!left, "Verin factors failed", True, "Wolfram factors failed"];')
    check = EXACT_MATRIX_CHECKS[kind] if predicate is None else predicate
    success = 'exact matrix result agrees' if predicate is None else 'exact matrix witness agrees'
    return (setup + f'c = ToExpression[{dumps(value)}]; ok = TrueQ[{check}]; '
            f'detail = If[ok, "{success}", "matrix result differs"];')
