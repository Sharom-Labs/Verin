"""The complex-component functions from Python: `abs()` (the magnitude),
and the generated methods `conjugate`, `real_part`, `imaginary_part`,
`sign`, and `phase`. The mathematics is tested in Rust
(crates/elementary-functions/tests)."""

from verin import Expression, Reals, Symbol

z = Symbol("z")
r = Symbol("r", domain=Reals)
i = Expression.parse("ⅈ")


def test_abs_is_the_magnitude():
    assert abs(z) == z.magnitude()
    assert str(abs(z)) == "|z|"
    assert str(abs(3 + 4 * i)) == "5"
    assert str(abs(-2 * z)) == "2·|z|"


def test_components_of_a_gaussian_number():
    w = 2 - 3 * i
    assert str(w.conjugate()) == "3·ⅈ + 2"
    assert str(w.real_part()) == "2"
    assert str(w.imaginary_part()) == "-3"


def test_real_arguments():
    assert r.conjugate() == r
    assert r.real_part() == r
    assert str(r.imaginary_part()) == "0"
    assert str((r**2 + 1).sign()) == "1"


def test_sign_of_a_sum_with_vanishing_algebraic_terms():
    value = Expression.parse(
        "sign(0*(-62/9)*root((t ↦ -3*t+31*t^3-1),0)^2"
        "+0*(31/9)*root((t ↦ -3*t+31*t^3-1),0)+1)"
    )
    assert value.numeric(bits=20).enclosure == Expression.parse("Interval(1, 1, false, false)")


def test_kept_forms_print_by_name():
    assert str(z.conjugate()) == "conjugate(z)"
    assert str(z.real_part()) == "real_part(z)"
    assert str(z.phase()) == "phase(z)"


def test_rectangular_identity():
    assert z.real_part() + i * z.imaginary_part() != z
    w = 5 + 12 * i
    assert w.real_part() + i * w.imaginary_part() == w
    assert str(w.sign()) == "12·ⅈ/13 + 5/13"


def test_code_form_round_trips():
    for e in [abs(z), z.conjugate(), z.real_part(), z.imaginary_part(), z.sign(), z.phase()]:
        code = repr(e)
        assert eval(code, {"z": z, "abs": abs}) == e, code


def test_parsing_bars():
    assert Expression.parse("|z| + 1") == abs(z) + 1
