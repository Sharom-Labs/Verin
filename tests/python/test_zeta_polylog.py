"""Certified zeta/polylogarithm values, parameter semantics and branch guards."""

import pytest

from verin import I, PrecisionNotReached, Rational, Symbol, Undefined, exact, special


def test_zeta_default_is_the_riemann_value():
    # ζ(2)=π²/6; ζ(2, 2) differs by exactly one.
    s = 2
    assert special.zeta_function(s) == special.zeta_function(s, a=1)
    with pytest.raises(TypeError):
        special.zeta_function(s, 2)
    for expr, value in [
        (special.zeta_function(s), "1.64493406684822643647241516664602518921894990"),
        (special.zeta_function(s, a=2), "0.64493406684822643647241516664602518921894990"),
    ]:
        assert exact(value).element_of(expr.numeric(bits=40).enclosure).always()


def test_hurwitz_zeta_complex_shape_uses_principal_powers():
    # Independent mpmath 1.3.0 reference, 75 digits.
    s = exact("2.25") + I / 2
    a = exact("0.75") + I / 4
    rect = special.zeta_function(s, a=a).numeric(bits=36).enclosure
    assert exact("2.046747527690980810173385368355337871447081").element_of(rect.real).always()
    assert exact("-1.52780419867864276652988087495682415303388").element_of(rect.imaginary).always()


def test_hurwitz_differentiation_in_a_at_order_zero():
    a = Symbol("a")
    derivative = special.zeta_function(0, a=a).derivative(a)
    assert derivative.substitute({a: 2}) == exact("-1")
    with pytest.raises(Undefined):
        derivative.substitute({a: -1})


def test_zeta_pole_is_not_a_finite_value():
    with pytest.raises(Undefined):
        special.zeta_function(1).numeric(bits=40)


def test_dilogarithm_interior_and_removable_derivative_at_zero():
    with pytest.raises(TypeError):
        special.polylog(1, 2)
    with pytest.raises(TypeError):
        special.polylog(1)
    # Independent mpmath 1.3.0 reference, 75 digits.
    interval = special.polylog(exact("0.5"), order=2).numeric(bits=40).enclosure
    assert exact("0.582240526465012505902656320159680108744198").element_of(interval).always()
    z = Symbol("z")
    derivative = special.polylog(z, order=2).derivative(z)
    assert derivative.substitute({z: 0}) == exact("1")
    with pytest.raises(Undefined):
        derivative.substitute({z: 2})


def test_riemann_zeta_derivative_applies_chain_rule_and_preserves_pole():
    t = Symbol("t")
    slope = special.zeta_function(t).derivative(t)
    composite = special.zeta_function(2 * t).derivative(t)
    assert composite.substitute({t: 2}) == 2 * slope.substitute({t: 4})
    with pytest.raises(Undefined):
        slope.substitute({t: 1})


@pytest.mark.parametrize("argument,expected", [(-90, "0"), (-3, "1/120"), (0, "-1/2"), (4, "pi^4/90")])
def test_zeta_exact_values(argument, expected):
    from verin import Expression

    assert special.zeta_function(argument) == Expression.parse(expected)


def test_zeta_far_left_complex_enclosure_uses_continuation():
    # mpmath at 90 digits; this lies beyond the direct Euler–Maclaurin route.
    z = exact("-79.125") + I / 4
    rect = special.zeta_function(z).numeric(bits=24).enclosure
    assert exact("308450885967062668455884526326432772323911123667641327.5882380847711224").element_of(rect.real).always()
    assert exact("-193671471966127992083011388704023753405226208125744011.2029220382473471").element_of(rect.imaginary).always()


def test_zeta_origin_series_has_exact_value_and_slope():
    from verin import Expression

    x = Symbol("riemann_zeta_origin_series_x")
    series = special.zeta_function(x).series_expansion(x, up_to=1)
    assert series.coefficient_of(power=x) == Expression.parse("-log(2*pi)/2")
    assert series.without_big_o() == Expression.parse("-1/2-riemann_zeta_origin_series_x*log(2*pi)/2")


def test_zeta_laurent_pole_and_constant():
    x = Symbol("riemann_zeta_laurent_x")
    series = special.zeta_function(x).series_expansion(x, at=1, up_to=0)
    assert series.coefficient_of(power=1/(x-1)) == exact("1")
    assert series.without_big_o() == 1/(x-1) - special.polygamma(1, order=0)


@pytest.mark.parametrize("side,sign", [("left", -1), ("right", 1)])
def test_zeta_signed_real_limits_at_its_pole(side, sign):
    from verin import infinity

    x = Symbol("riemann_zeta_pole_limit_x")
    assert special.zeta_function(x).limit(x, to=1, side=side) == sign * infinity


def test_hurwitz_shift_agrees_with_riemann_at_noninteger_order():
    # ζ(s,2) = ζ(s,1) - 1; compare independent certified routes.
    s = exact("2.5")
    a = special.zeta_function(s, a=2).numeric(bits=28).enclosure
    b = (special.zeta_function(s) - 1).numeric(bits=28).enclosure
    reference = exact("0.3414872572509171797567696933486121366230376")
    assert reference.element_of(a).always()
    assert reference.element_of(b).always()


def test_hurwitz_printed_keyword_call_round_trips():
    from verin import Expression

    expr = special.zeta_function(exact("1.5"), a=exact("1.25"))
    assert Expression.parse(str(expr)) == expr


def test_zeta_tends_to_one_along_the_positive_real_ray():
    from verin import infinity

    x = Symbol("riemann_zeta_limit_x")
    assert special.zeta_function(2 * x + 1).limit(x, to=infinity) == exact("1")


def test_zeta_regular_finite_limit_is_its_value():
    from verin import pi

    x = Symbol("riemann_zeta_regular_limit")
    assert special.zeta_function(x).limit(x, to=pi) == special.zeta_function(pi)



def test_dilogarithm_encloses_off_disk_principal_value():
    z = 1 + 2 * I
    rect = special.polylog(z, order=2).numeric(bits=28).enclosure
    # Independent mpmath, 90 decimal digits.
    assert exact("-0.0594747986738094751213122248101992186977350798587311368240976938042758175516").element_of(rect.real).always()
    assert exact("2.07264797177475670867075413083924942041343053103583985784746300448246947165").element_of(rect.imaginary).always()


@pytest.mark.parametrize("z,order", [(I * exact("0.75"), 2), (2 * I, 3)], ids=["inside", "outside"])
def test_polylogarithm_enclosures_satisfy_duplication_off_the_real_axis(z, order):
    li = lambda arg: special.polylog(arg, order=order)
    # Shift the zero residual to 1+i for a significant-digit request.
    shifted = 1 + I + 2**(order-1) * (li(z) + li(-z)) - li(z**2)
    rect = shifted.numeric(bits=12).enclosure
    enclosed_real = exact("1").element_of(rect.real).always()
    enclosed_imaginary = exact("1").element_of(rect.imaginary).always()
    assert enclosed_real and enclosed_imaginary


def test_polylog_origin_jet_depends_on_the_order():
    x = Symbol("polylog_origin_x")
    germ = special.polylog(x, order=2).series_expansion(x, up_to=3)
    assert germ.coefficient_of(power=x**3) == 1/exact("9")


def test_dilogarithm_has_a_logarithmic_germ_on_approach_to_one():
    x = Symbol("dilogarithm_left_endpoint_x")
    germ = special.polylog(x, order=2).series_expansion(x, at=1, up_to=1, side="left")
    # At x=7/8, the jet is π²/6 + (log(1/8)-1)/8.
    value = germ.without_big_o().substitute({x: exact("0.875")})
    assert exact("1.26000387413824694544095312109922").element_of(value.numeric(bits=22).enclosure).always()


@pytest.mark.parametrize("point,order,real,imaginary", [
    (-3, 3, "-2.34879055458407655780587066980679877811372484281262041120975552", None),
    (2 + I / 2, 4, "2.24470867562794686585320787816819226611114113796557007623925644",
     "0.82519045982867664060235795247716016980714069775092413938274081"),
], ids=["odd-real", "even-complex"])
def test_positive_integer_polylog_inversion_encloses_the_principal_value(point, order, real, imaginary):
    # mpmath at 90 decimal digits; neither point lies in the defining disk.
    value = special.polylog(point, order=order).numeric(bits=24).enclosure
    enclosed_real = exact(real).element_of(value if imaginary is None else value.real).always()
    enclosed_imaginary = imaginary is None or exact(imaginary).element_of(value.imaginary).always()
    assert enclosed_real and enclosed_imaginary


@pytest.mark.parametrize("point,real,imaginary", [
    (exact("-1.125"), "-0.6504670973315183824258320776403503436447803113007839375561056940153", None),
    (exact("-1.0625") + I / 16, "-0.6286307969152380625932761380493542851704930931654411666329969309979",
     "0.02276106980200232488013381885311070421734047960610130914973543036517"),
], ids=["negative-real", "complex"])
def test_noninteger_polylog_encloses_principal_values_in_the_left_chart(point, real, imaginary):
    # Independent mpmath at 90 decimal digits. Both points lie outside the defining disk.
    value = special.polylog(point, order=exact("0.5")).numeric(bits=14).enclosure
    enclosed_real = exact(real).element_of(value if imaginary is None else value.real).always()
    enclosed_imaginary = imaginary is None or exact(imaginary).element_of(value.imaginary).always()
    assert enclosed_real and enclosed_imaginary


def test_polylog_specializes_to_zeta_at_the_convergent_endpoint():
    from verin import pi

    assert special.polylog(1, order=2) == pi**2/6


def test_polylog_exact_negative_order_is_a_rational_value_off_the_cut():
    assert special.polylog(-2, order=-2) == exact("2") / exact("27")


def test_polylog_retains_the_chain_rule_for_varying_order():
    s = Symbol("polylog_order_chain_x")
    point = exact("0.5")
    slope = special.polylog(point, order=s).derivative(s)
    composite = special.polylog(point, order=3*s+1).derivative(s)
    assert composite.substitute({s: 2}) == 3 * slope.substitute({s: 7})


def test_polylog_regular_finite_limit_is_the_principal_value():
    x = Symbol("polylog_regular_limit_x")
    q = exact("-2.5")
    assert special.polylog(x, order=2).limit(x, to=q) == special.polylog(q, order=2)


def test_hurwitz_origin_jet_at_half_shift_has_the_lerch_slope():
    x = Symbol("hurwitz_lerch_slope_x")
    germ = special.zeta_function(x, a=exact("0.5")).series_expansion(x, up_to=1)
    # ζ(s, 1/2) = (2^s - 1)ζ(s), so ζ'(0, 1/2) = -log(2)/2.
    slope = germ.coefficient_of(power=x)
    enclosed = exact("-0.34657359027997265470861606072909").element_of(slope.numeric(bits=20).enclosure).always()
    assert enclosed


def test_hurwitz_laurent_constant_retains_the_shift():
    x = Symbol("hurwitz_laurent_shift_x")
    germ = special.zeta_function(x, a=2).series_expansion(x, at=1, up_to=0)
    # ζ(s,2) = ζ(s) - 1, giving the Laurent constant γ - 1.
    c = germ.coefficient_of(power=x**0)
    enclosed = exact("-0.42278433509846713939348790991759").element_of(c.numeric(bits=20).enclosure).always()
    assert enclosed


def test_hurwitz_shift_series_keeps_the_removable_bernoulli_coefficient():
    from verin import Expression

    x = Symbol("hurwitz_bernoulli_shift_x")
    germ = special.zeta_function(-1, a=1 + x).series_expansion(x, up_to=2)
    # ζ(−1,a) = −B₂(a)/2; its quadratic term survives the removable pole.
    assert germ.without_big_o() == Expression.parse("-1/12 - hurwitz_bernoulli_shift_x/2 - hurwitz_bernoulli_shift_x^2/2")


def test_hurwitz_shift_series_at_zero_preserves_the_principal_power():
    from verin import Expression

    x = Symbol("hurwitz_zero_shift_x")
    germ = special.zeta_function(2, a=x).series_expansion(x, up_to=1, side="right")
    assert germ.coefficient_of(power=x**-2) == exact("1")
    assert germ.coefficient_of(power=x**0) == Expression.parse("pi^2/6")
    assert germ.coefficient_of(power=x) == -2 * special.zeta_function(3)


@pytest.mark.parametrize("point,shift,real,imaginary", [
    (exact("1.5"), exact("1.25"),
     "-4.03030406990943222877334983242584597607584092766832314141791613", None),
    (exact("-0.75") + I / 4, exact("0.875") + I / 8,
     "-0.154147596788797525484664173380682943661531429030028008170480378",
     "-0.152905530932603043177842554166853053059498044850330275613165315"),
    (-2, None, "-0.0304484570583932707802515304711547766470004835449739362529718899", None),
    (-80, None, "5003895808312092568731330230140524756596344722755294946.8576998213", None),
    (exact("-65.5") + I / 4, None,
     "1242281935958435383797227470631174559641.90866569099658708220901657667564",
     "664969842080301771078732152611733653373.26743216283229694122310915310341"),
], ids=["real-hurwitz", "complex-hurwitz", "riemann-trivial-zero", "reflected-zero", "reflected-complex"])
def test_zeta_order_derivative_encloses_the_continued_value(point, shift, real, imaginary):
    s = Symbol("zeta_partial_s")
    zeta = special.zeta_function(s) if shift is None else special.zeta_function(s, a=shift)
    value = zeta.derivative(s).substitute({s: point}).numeric(bits=18).enclosure
    # mpmath 1.4.1 at 80 decimal digits, differentiating in order.
    enclosed_real = exact(real).element_of(value if imaginary is None else value.real).always()
    enclosed_imaginary = imaginary is None or exact(imaginary).element_of(value.imaginary).always()
    assert enclosed_real and enclosed_imaginary


def test_polylog_encloses_the_order_derivative_inside_the_disk():
    # mpmath at 90 decimal digits, differentiating in complex order.
    s = Symbol("polylog_complex_order_s")
    function = special.polylog((1 + I) / 8, order=s)
    value = function.derivative(s).substitute({s: (3 + I) / 4}).numeric(bits=16).enclosure
    enclosed_real = exact("-0.000386967303748490452929450139146767872191").element_of(value.real).always()
    enclosed_imaginary = exact("-0.015125541614567584354425113188283548083788").element_of(value.imaginary).always()
    assert enclosed_real and enclosed_imaginary


@pytest.mark.parametrize("point,reference,imaginary", [
    (exact("-1.25"), "-0.256160918540231939688085223896709149665943067924158462830457248", None),
    (-1 + I / 4, "-0.19324935684748385897055195534954839557312175459660085705981974",
     "0.0633886205038038409349790911148035077646506863394357300307153581"),
])
def test_polylog_encloses_the_order_derivative_outside_the_disk(point, reference, imaginary):
    # Independent 75-digit quadrature of the differentiated Mellin integral.
    s = Symbol("polylog_left_order_s")
    slope = special.polylog(point, order=s).derivative(s).substitute({s: exact("0.5")})
    value = slope.numeric(bits=12).enclosure
    if imaginary is None:
        assert exact(reference).element_of(value).always()
    else:
        assert exact(reference).element_of(value.real).always()
        assert exact(imaginary).element_of(value.imaginary).always()


def test_polylog_order_derivative_at_minus_one_cancels_the_zeta_pole():
    from verin import log

    s = Symbol("polylog_eta_order_s")
    value = special.polylog(-1, order=s).derivative(s).substitute({s: 1})
    # (2^(1-s)-1) ζ(s) has a removable pole at s=1. Its slope is
    # log(2)^2/2 - γ log(2), independently from the zeta Laurent germ.
    ln2 = log(2)
    expected = ln2 * (ln2 / 2 + special.polygamma(1, order=0))
    assert exact("1").element_of((1 + value - expected).numeric(bits=12).enclosure).always()


def test_hurwitz_nonpositive_integer_orders_produce_exact_values():
    # ζ(s,1/2)=(2**s−1)ζ(s); shifting the parameter adds a finite sum.
    a = exact("1.5")
    assert special.zeta_function(-2, a=a) == exact("-0.25")
    # B₂(1/2+i)=(i)**2−1/12; use a complex shift in the right half-plane.
    value = special.zeta_function(-1, a=exact("0.5") + I)
    assert value.expand() == 13 / exact("24")


def test_hurwitz_negative_order_does_not_remove_the_shift_domain():
    with pytest.raises(PrecisionNotReached):
        special.zeta_function(-1, a=-1).numeric(bits=12)


@pytest.mark.parametrize("offset,reference", [
    (Rational(-1, 2), "1.77245385090551602729816748334114518279754945612238712821380779"),
    (Rational(1, 2), "-3.54490770181103205459633496668229036559509891224477425642761558"),
])
def test_polylog_retains_fractional_coefficients_at_one(offset, reference):
    t = Symbol("polylogarithm_fractional_endpoint")
    result = special.polylog(1 - t, order=1 + offset).series_expansion(t, up_to=1, side="right")
    coefficient = result.coefficient_of(power=t**offset)
    assert exact(reference).element_of(coefficient.numeric(bits=18).enclosure).always()


def test_dilogarithm_jet_at_nonzero_interior_center():
    from verin import log

    t = Symbol("dilogarithm_displaced_argument")
    f = special.polylog(Rational(1, 2) + t, order=2)
    result = f.series_expansion(t, up_to=2)
    # F′(z) = −log(1−z)/z; F″(1/2)/2 = 2−2log(2).
    second = result.coefficient_of(power=t**2)
    residual = second + 2*log(2) - 1
    assert exact("1").element_of(residual.numeric(bits=13).enclosure).always()


def test_positive_order_polylog_diverges_on_the_negative_real_tail():
    from verin import Reals, infinity

    t = Symbol("polylogarithm_negative_tail", domain=Reals)
    f = special.polylog(-t**2, order=Rational(1, 2))
    assert f.limit(t, to=infinity) == -infinity
