"""The Python suite runs with the disk cache off (cache tests turn it on in
a temporary folder), whatever runs it."""

from inspect import isdatadescriptor
import os

import pytest

os.environ.setdefault("VERIN_CACHE", "off")


def pytest_configure(config):
    config.addinivalue_line("markers", "slow: run in the nightly Python tier")


@pytest.fixture
def public_operation():
    import verin as v

    def check(owner, member, mode):
        if owner == "_RingElement":
            ring, x = v.PolynomialRing("reachability_x", coefficient_domain=v.Rationals)
            target = type(ring(x + 1))
        elif owner.startswith("verin."):
            from importlib import import_module

            target = import_module(owner)
        elif owner == "OffsetScale":
            target = type(v.units.temperature.celsius)
        else:
            target = v if owner == "verin" else getattr(v, owner)
        exported = getattr(target, member)
        if mode == "property":
            assert isdatadescriptor(exported)
        elif mode == "value":
            assert isinstance(exported, v.Expression)
        elif mode in ("lazy", "report"):
            assert callable(getattr(exported, mode))
        else:
            assert callable(exported)

    return check
