"""Inputs of the size sweeps, generated as text both systems read: Verin's
parser takes `**`, the Wolfram kernel `^` (see `wolfram`). Pseudo-random
coefficients come from a fixed linear congruential generator, so every run
and both systems see the same inputs.
"""

from fractions import Fraction


class Random:
    """A small deterministic generator (64-bit LCG, high bits)."""

    def __init__(self, seed: int):
        self.state = seed & (2**64 - 1)

    def next(self) -> int:
        self.state = (self.state * 6364136223846793005 + 1442695040888963407) % 2**64
        return self.state >> 33

    def integer(self, low: int, high: int) -> int:
        return low + self.next() % (high - low + 1)


def wolfram(text: str) -> str:
    return text.replace("**", "^").replace("_", "U")


def univariate(coefficients: list[int], x: str = "x") -> str:
    """`c0 + c1*x + ...` (lowest degree first)."""
    terms = []
    for degree, c in enumerate(coefficients):
        if c == 0:
            continue
        power = "" if degree == 0 else (x if degree == 1 else f"{x}**{degree}")
        if not power:
            terms.append(f"({c})")
        else:
            terms.append(f"({c})*{power}")
    return " + ".join(terms) or "0"


def multiply(a: list[int], b: list[int]) -> list[int]:
    if min(len(a), len(b)) >= 64:
        # Deterministic workload construction is untimed, but quadratic
        # Python setup makes even one degree-50,000 probe expensive. Pack
        # each signed coefficient in a byte-aligned lane wide enough for
        # every coefficient of the product, then use one integer multiply.
        bound = min(len(a), len(b)) * max(map(abs, a)) * max(map(abs, b))
        width = (bound.bit_length() + 8) // 8
        base = 1 << (8 * width)

        def pack(values):
            carry = 0
            data = bytearray()
            for value in values:
                carry, digit = divmod(value + carry, base)
                data.extend(digit.to_bytes(width, 'little'))
            return int.from_bytes(data, 'little') + (carry << (8 * len(data)))

        count = len(a) + len(b) - 1
        data = (pack(a) * pack(b)).to_bytes(count * width, 'little', signed=True)
        product = []
        carry = 0
        for i in range(0, len(data), width):
            digit = int.from_bytes(data[i:i + width], 'little') + carry
            carry = int(digit >= base // 2)
            product.append(digit - base * carry)
        return product
    product = [0] * (len(a) + len(b) - 1)
    for i, p in enumerate(a):
        if p:
            for j, q in enumerate(b):
                product[i + j] += p * q
    return product


def random_dense(rng: Random, degree: int, bound: int = 9) -> list[int]:
    coefficients = [rng.integer(-bound, bound) for _ in range(degree)]
    return coefficients + [rng.integer(1, bound)]


def swinnerton_dyer(k: int) -> list[int]:
    """The minimal polynomial of sqrt(2) + sqrt(3) + ... + sqrt(p_k), of
    degree 2^k: irreducible, yet it splits into factors of degree at most
    2 modulo every prime (the classic hard case for Zassenhaus)."""
    primes = [2, 3, 5, 7, 11, 13, 17, 19][:k]
    # Polynomials over Z[sqrt(p)]: coefficients (rational part, sqrt part).
    polynomial = [-primes[0], 0, 1]
    for p in primes[1:]:
        shifted_plus = _shift(polynomial, p, 1)
        shifted_minus = _shift(polynomial, p, -1)
        product = [(0, 0)] * (len(shifted_plus) + len(shifted_minus) - 1)
        for i, (a, b) in enumerate(shifted_plus):
            for j, (c, d) in enumerate(shifted_minus):
                r, s = product[i + j]
                product[i + j] = (r + a * c + b * d * p, s + a * d + b * c)
        assert all(s == 0 for _, s in product)
        polynomial = [r for r, _ in product]
    return polynomial


def _shift(polynomial: list[int], p: int, sign: int) -> list[tuple[int, int]]:
    """polynomial(x - sign*sqrt(p)) with coefficients in Z[sqrt(p)]."""
    result = [(0, 0)] * len(polynomial)
    power = [(1, 0)]  # (x - sign*sqrt p)^k
    for c in polynomial:
        for i, (a, b) in enumerate(power):
            r, s = result[i]
            result[i] = (r + c * a, s + c * b)
        next_power = [(0, 0)] * (len(power) + 1)
        for i, (a, b) in enumerate(power):
            r, s = next_power[i + 1]
            next_power[i + 1] = (r + a, s + b)
            r, s = next_power[i]
            # times -sign*sqrt(p): (a + b sqrt p)(-sign sqrt p) = -sign*b*p - sign*a sqrt p
            next_power[i] = (r - sign * b * p, s - sign * a)
        power = next_power
    return result


def cyclic(n: int) -> tuple[list[str], list[str]]:
    variables = [f"x{i}" for i in range(1, n + 1)]
    polynomials = []
    for length in range(1, n):
        terms = []
        for start in range(n):
            terms.append("*".join(variables[(start + j) % n] for j in range(length)))
        polynomials.append(" + ".join(terms))
    polynomials.append("*".join(variables) + " - 1")
    return polynomials, variables


def katsura(n: int) -> tuple[list[str], list[str]]:
    """Katsura-n: n + 1 unknowns u0..un."""
    variables = [f"u{i}" for i in range(n + 1)]

    def u(index: int) -> str | None:
        index = abs(index)
        return variables[index] if index <= n else None

    polynomials = [" + ".join([variables[0]] + [f"2*{v}" for v in variables[1:]]) + " - 1"]
    for m in range(n):
        terms = []
        for i in range(-n, n + 1):
            a, b = u(i), u(m - i)
            if a and b:
                terms.append(f"{a}*{b}")
        polynomials.append(" + ".join(terms) + f" - {variables[m]}")
    return polynomials, variables


def rational_matrix(rng: Random, n: int) -> list[list[str]]:
    return [[str(Fraction(rng.integer(-99, 99), rng.integer(1, 9))) for _ in range(n)] for _ in range(n)]


def polynomial_matrix(rng: Random, n: int) -> list[list[str]]:
    """Entries `a + b*x` with small random integers."""
    return [[f"{rng.integer(-9, 9)} + {rng.integer(-9, 9)}*x" for _ in range(n)] for _ in range(n)]


def symbolic_matrix(n: int) -> list[list[str]]:
    return [[f"a_{i}_{j}" for j in range(1, n + 1)] for i in range(1, n + 1)]


def point(names: list[str], seed: int = 7) -> dict[str, str]:
    """Rational values for fingerprints, distinct and away from 0 and 1."""
    rng = Random(seed)
    return {name: f"{rng.integer(2, 97)}/{rng.integer(101, 199)}" for name in names}


def wolfram_matrix(rows: list[list[str]]) -> str:
    return "{" + ", ".join("{" + ", ".join(wolfram(e) for e in row) + "}" for row in rows) + "}"


def wolfram_name(name: str) -> str:
    """Verin symbol names with underscores, as Wolfram symbols."""
    return name.replace("_", "U")
