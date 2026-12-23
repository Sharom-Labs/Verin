"""Exact integer decisions and arithmetic on the public number-theory module."""

from datetime import timedelta
from math import gcd, lcm, prod

import pytest

from verin import Integer, InvalidArgument, Rational, Undefined, Unknown, number_theory as nt
from verin.errors import InsufficientEvidence


@pytest.mark.parametrize("n, answer", [
    (-7, False), (0, False), (1, False), (2, True), (341, False),
    (Integer(1_000_000_000_039), True), (2**64 + 1, False),
    (2**64 + 13, Unknown), (2**89 - 1, True),
])
def test_primality_never_promotes_a_probable_prime(n, answer):
    assert nt.is_prime(n) is answer


def test_next_prime_is_strict_and_does_not_skip_undecided_candidates():
    assert nt.next_prime(-1) == 2
    assert nt.next_prime(2) == 3
    assert nt.next_prime(10**12) == 1_000_000_000_039
    with pytest.raises(InsufficientEvidence, match="probably prime"):
        nt.next_prime(2**64 + 12)


@pytest.mark.parametrize("n", [1, 2, 16, 23, 49, 64, 81, 90, 121, 210, 360])
def test_factorization_totient_and_divisor_sum_agree_with_their_definitions(n):
    factors = nt.prime_factors(n)
    assert isinstance(factors, dict)
    assert prod(p**k for p, k in factors.items()) == n
    assert all(k > 0 and all(p % d for d in range(2, p)) for p, k in factors.items())
    assert nt.euler_totient(n) == sum(gcd(k, n) == 1 for k in range(n))
    assert nt.divisor_sum(n) == sum(k for k in range(1, n + 1) if n % k == 0)


def test_divisor_sum_can_exceed_a_machine_word():
    assert nt.divisor_sum(3 * 2**62) == 4 * (2**63 - 1)


@pytest.mark.parametrize("fn", [nt.prime_factors, nt.euler_totient, nt.divisor_sum])
def test_factorization_based_operations_reject_invalid_or_unsupported_inputs(fn):
    for n in (0, -2, Rational(3, 2), True):
        with pytest.raises(InvalidArgument):
            fn(n)
    with pytest.raises(InsufficientEvidence, match=r"below 2\^64"):
        fn(2**64 + 1)


def test_factorization_can_stop_without_returning_an_unproved_factor():
    stopped = nt.prime_factors(360, budget=timedelta(0))
    assert not stopped.is_complete()
    assert [part.reason for part in stopped.incomplete_parts()] == ["time_limit"]
    assert nt.prime_factors(360) == {2: 3, 3: 2, 5: 1}


@pytest.mark.parametrize("moduli, x", [([], -2), ([3, 5, 7], 23), ([6, 8], -2), ([1, 9], -51), ([2, 2**67 + 1], 2**67)])
def test_chinese_remainder_returns_the_canonical_simultaneous_residue(moduli, x):
    residues = [x - 2*m for m in moduli]
    assert nt.chinese_remainder(residues, moduli=moduli) == x % lcm(*moduli)


def test_chinese_remainder_rejects_malformed_and_inconsistent_congruences():
    with pytest.raises(Undefined, match="inconsistent"):
        nt.chinese_remainder([0, 1], moduli=[2, 4])
    with pytest.raises(InvalidArgument):
        nt.chinese_remainder([1], moduli=[-3])
    with pytest.raises(InvalidArgument):
        nt.chinese_remainder([1, 2], moduli=[3])
    with pytest.raises(TypeError):
        nt.chinese_remainder([1], [3])
