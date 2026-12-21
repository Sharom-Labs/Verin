"""Size lifts of scalar simplification fixtures, with independent answers."""

from itertools import combinations
from math import isqrt

from mathematica_verin import to_wolfram


def surd_square(size):
    # The three-surd-square family with independent positive square roots.
    # The radicand is expanded by multiplying out the square, not by either CAS.
    primes = []
    n = 2
    while len(primes) < size:
        if all(n % p for p in primes if p <= isqrt(n)):
            primes.append(n)
        n += 1
    terms = [str(sum(primes)), *(f'2*sqrt({p*q})' for p, q in combinations(primes, 2))]
    return dict(expression=f"sqrt({' + '.join(terms)})",
                reference=' + '.join(f'sqrt({p})' for p in primes))


def shifted_double_angles(size):
    # Shift copies of the double-angle quotient on the same free variable.
    # Distinct translates prevent the constructor folding identical terms.
    angles = [f'(x+{k})' for k in range(1, size + 1)]
    expression = ' + '.join(f'sin(2*{a})/(sin{a}*cos{a})' for a in angles)
    probes = [{'x': point} for k in sorted({1, (size+1)//2, size})
              for point in (str(-k), f'Pi/2-{k}')]
    return dict(expression=expression, reference=str(2 * size), probes=probes)


FAMILIES = {
    'surd-square': surd_square,
    'shifted-double-angles': shifted_double_angles,
}


RUNGS = {
    'surd-square': (2, 3, 4, 5, 6),
    'shifted-double-angles': (1, 16, 64, 128, 192, 224, 256),
}


def ladder_cases(families, sizes=()):
    """Return independently selectable, deterministic cases; size is generator width."""
    for family in dict.fromkeys(families):
        for size in sorted(set(sizes or RUNGS[family])):
            if size < 1:
                raise ValueError('ladder sizes must be positive')
            yield dict(id=f'ladder-{family}-{size}', family=family, size=size, **FAMILIES[family](size))


SEARCH_BUDGET_MS = 4000


def _search_sweep(family, size):
    case, = ladder_cases([family], [size])
    source = case["expression"]
    return dict(
        verin=dict(operation="simplify", expressions=[source], strategy="search",
                   budget_ms=SEARCH_BUDGET_MS),
        setup=f"simplifySource = {to_wolfram(source)};",
        body=f"FullSimplify[simplifySource, TimeConstraint -> {SEARCH_BUDGET_MS}/1000]",
        check="simplify", simplify_case=case,
    )


def surd_square_search(size):
    return _search_sweep("surd-square", size)


def shifted_double_angles_search(size):
    return _search_sweep("shifted-double-angles", size)


SIMPLIFY_SWEEPS = {
    "simplify_surd_square": (surd_square_search, RUNGS["surd-square"], "principal square root of an expanded surd square"),
    "simplify_shifted_double_angles": (shifted_double_angles_search, RUNGS["shifted-double-angles"], "sum of shifted double-angle quotients"),
}
