"""Run both integration regressions against Rust, C, and Python."""

import subprocess
from pathlib import Path

import pytest
from verin import Expression, Reals, Symbol

ROOT = Path(__file__).resolve().parents[2]


@pytest.mark.parametrize("case", ["observe_lazy_guard", "defer_equal_bounds"])
def test_integration_surfaces(case):
    r = Symbol("r", domain=Reals)
    if case == "observe_lazy_guard":
        source = (r**2 - 1) / (r - 1)
        result = source.cancel.lazy().integrate(r, method="hermite")
        assert result.is_complete()
        assert result == Expression.parse("r^2/2 + r  (r ≠ 1)")
    else:
        result = r.integrate(r, over=(0, 0))
        assert result.is_deferred
        assert result.evaluate() == Expression.parse("0")

    # This contract test exercises both the typed Rust API and the C exports.
    name = f"integration::integration_surfaces_{case}"
    result = subprocess.run(
        ["cargo", "test", "-p", "verin-c", name, "--", "--exact"],
        cwd=ROOT, text=True, capture_output=True,
    )
    assert result.returncode == 0 and "1 passed" in result.stdout, result.stdout + result.stderr
