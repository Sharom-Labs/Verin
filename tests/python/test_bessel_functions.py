"""Principal cylindrical and spherical Bessel functions, including their cuts."""

import pytest

from verin import PrecisionNotReached, Rational, Reals, Symbol, Undefined, exact, special


# Decimal references: mpmath 1.4.1 at 75 digits, rounded to 62 significant digits.

@pytest.mark.parametrize("fun,ref", [
    (special.bessel_first_kind, "0.76519768655796655144971752610266322090927428975532524186154755"),
    (special.bessel_second_kind, "0.088256964215676957982926766023515162827817523090675546711043848"),
    (special.modified_bessel_first_kind, "1.2660658777520083355982446252147175376076703113549622068081353"),
    (special.modified_bessel_second_kind, "0.42102443824070833333562737921260903613621974822666047229896955"),
    (special.spherical_bessel_first_kind, "0.84147098480789650665250232163029899962256306079837106567275171"),
    (special.spherical_bessel_second_kind, "-0.54030230586813971740093660744297660373231042061792222767009726"),
])
def test_order_zero_encloses_reference_on_positive_axis(fun, ref):
    assert exact(ref).element_of(fun(1, order=0).numeric(bits=16).enclosure).always()


@pytest.mark.parametrize("fun,imaginary", [
    (special.hankel_first_kind, "0.088256964215676957982926766023515162827817523090675546711043848"),
    (special.hankel_second_kind, "-0.088256964215676957982926766023515162827817523090675546711043848"),
])
def test_hankel_kinds_have_opposite_imaginary_parts(fun, imaginary):
    rect = fun(1, order=0).numeric(bits=16).enclosure
    assert exact("0.76519768655796655144971752610266322090927428975532524186154755").element_of(rect.real).always()
    assert exact(imaginary).element_of(rect.imaginary).always()


def test_cylindrical_negative_integer_is_not_a_parameter_pole():
    value = special.bessel_first_kind(-1, order=-1).numeric(bits=16).enclosure
    assert exact("0.44005058574493351595968220371891491312737230199276525113675817").element_of(value).always()


@pytest.mark.parametrize("twice_order", [1, 3])
def test_noninteger_cylindrical_does_not_certify_a_value_on_the_cut(twice_order):
    with pytest.raises(PrecisionNotReached):
        special.bessel_first_kind(-1, order=Rational(twice_order, 2)).numeric(bits=16)


def test_second_kind_origin_is_not_finite():
    with pytest.raises(Undefined):
        special.modified_bessel_second_kind(0, order=0).numeric(bits=16)


def test_cylindrical_derivative_chain_rule_at_origin():
    x = Symbol("bessel_x", domain=Reals)
    d = special.bessel_first_kind(2 * x, order=1).derivative(x)
    value = d.substitute({x: 0}).numeric(bits=16).enclosure
    assert Rational(1, 1).element_of(value).always()


def test_bessel_order_is_required_by_keyword():
    with pytest.raises(TypeError):
        special.bessel_first_kind(1, 0)


@pytest.mark.parametrize("fn,expected", [
    (special.bessel_first_kind, "-1/16"),
    (special.modified_bessel_first_kind, "1/16"),
])
def test_cylindrical_order_one_cubic_series_coefficient(fn, expected):
    from verin import Expression

    x = Symbol("cylindrical_order_one_series_x")
    series = fn(x, order=1).series_expansion(x, up_to=3)
    assert series.coefficient_of(power=x**3) == Expression.parse(expected)


@pytest.mark.parametrize("order,reference", [
    (0, "1.000015259836933648114294667806876425885073613541577310582555243154"),
    (-4, "0.9990390995881412152878100625176293357684378827162120133294562555261"),
    (Rational(-1, 4), "1.00001144485586861544814494313210787142327123731897343026458658257"),
    (64, "0.778801772866659022390564014261263588082933053797170528346104203917"),
])
def test_modified_bessel_i_encloses_large_positive_values(order, reference):
    from verin import Expression

    # Independently scaled mpmath values at 90 digits. Keeping the scale
    # symbolic exercises the numerical value without storing a huge integer.
    scale = Expression.parse("sqrt(16384*pi)*exp(-8192)")
    value = scale * special.modified_bessel_first_kind(8192, order=order)
    assert exact(reference).element_of(value.numeric(bits=30).enclosure).always()


def test_modified_bessel_i_large_positive_values_satisfy_the_order_recurrence():
    x = 8192
    fun = special.modified_bessel_first_kind
    ratio = (fun(x, order=2) + Rational(2, x) * fun(x, order=1)) / fun(x, order=0)
    assert exact("1").element_of(ratio.numeric(bits=30).enclosure).always()


def test_modified_bessel_k_encloses_nonhalf_integer_tail():
    reference = exact("5.18076454109493975025538416234671612782024940889258673309103483448297636493e-113")
    value = special.modified_bessel_second_kind(256, order=Rational(1, 4))
    assert reference.element_of(value.numeric(bits=24).enclosure).always()


@pytest.mark.parametrize("fn,reference", [
    (special.bessel_first_kind, "0.0146103998608702482611958553403810055987663509753256222921661022856609639133"),
    (special.bessel_second_kind, "-0.0202048295772575714701477995043454914134314614809635840981034544765897671927"),
])
def test_cylindrical_order_zero_encloses_large_oscillatory_values(fn, reference):
    value = fn(1024, order=0).numeric(bits=24).enclosure
    assert exact(reference).element_of(value).always()


def test_cylindrical_integer_does_not_acquire_a_cut_in_a_finite_limit():
    x = Symbol("cylindrical_negative_integer_limit_x")
    value = special.bessel_first_kind(x, order=2).limit(x, to=-3)
    assert value == special.bessel_first_kind(-3, order=2)


def test_modified_bessel_k_encloses_complex_half_integer_tail():
    from verin import I

    value = special.modified_bessel_second_kind(64 - 50 * I, order=Rational(9, 2))
    rect = value.numeric(bits=24).enclosure
    re = exact("2.43284181662484228405083983364875095026802934659479537515803784196298693552e-29")
    im = exact("3.45738180327066307227362740635513640960722971251802388973016306106337528171e-30")
    assert re.element_of(rect.real).always()
    assert im.element_of(rect.imaginary).always()


@pytest.mark.parametrize("fn,real,imag", [
    (special.bessel_first_kind, "-0.26462552146172828936296559071439134582136115562580087774459198606", None),
    (special.bessel_second_kind, "0.46305607814301199986373302375347588246671509399067499707322537187", None),
    (special.modified_bessel_first_kind, "2.1073481904113827164234669368585665769530003669629784523362018099", None),
    (special.modified_bessel_second_kind, "-0.050453934108019469918389979440508618776936322081227779573286828904", None),
    (special.hankel_first_kind, "-0.26462552146172828936296559071439134582136115562580087774459198606", "0.46305607814301199986373302375347588246671509399067499707322537187"),
    (special.hankel_second_kind, "-0.26462552146172828936296559071439134582136115562580087774459198606", "-0.46305607814301199986373302375347588246671509399067499707322537187"),
    (special.spherical_bessel_first_kind, "-0.099223974528573289161836844443301768493359353437836192259495426948", None),
    (special.spherical_bessel_second_kind, "0.36699571234382703496085546406070195287372066248518040631431175269", None),
])
def test_bessel_quadratic_germ_at_positive_argument_center(fn, real, imag):
    # Stored coefficients from differentiating the composed mpmath function.
    t = Symbol("bessel_regular_composition_t")
    jet = fn(2 + t + t*t, order=1).series_expansion(t, up_to=2)
    box = jet.coefficient_of(power=t**2).numeric(bits=16).enclosure
    if imag is None:
        assert exact(real).element_of(box).always()
    else:
        assert exact(real).element_of(box.real).always()
        assert exact(imag).element_of(box.imaginary).always()


@pytest.mark.parametrize("fn,power,coefficient", [
    (special.spherical_bessel_first_kind, 4, Rational(-1, 210)),
    (special.spherical_bessel_second_kind, -1, Rational(-1, 2)),
])
def test_integer_degree_spherical_bessel_origin_needs_no_branch_side(fn, power, coefficient):
    x = Symbol("spherical_integer_degree_origin_x")
    germ = fn(x, order=2).series_expansion(x, up_to=4)
    assert germ.coefficient_of(power=x**power) == coefficient


@pytest.mark.parametrize("fn,power,ref", [
    (special.spherical_bessel_first_kind, Rational(1, 2), "0.62665706865775012560394132120276131325"),
    (special.spherical_bessel_second_kind, Rational(-3, 2), "-0.79788456080286535587989211986876373695"),
])
def test_noninteger_spherical_bessel_origin_includes_the_principal_scale(fn, power, ref):
    x = Symbol("spherical_fractional_degree_origin_x")
    germ = fn(x, order=Rational(1, 2)).series_expansion(x, up_to=1, side="right")
    coefficient = germ.coefficient_of(power=x**power)
    assert exact(ref).element_of(coefficient.numeric(bits=16).enclosure).always()


@pytest.mark.parametrize("fn,imaginary", [
    (special.hankel_first_kind, "-1.0743757779660044749859913417857276583957748286184914662684405812"),
    (special.hankel_second_kind, "1.0743757779660044749859913417857276583957748286184914662684405812"),
])
def test_hankel_origin_singular_germ_has_the_kind_specific_imaginary_part(fn, imaginary):
    x = Symbol("hankel_fractional_origin_x")
    germ = fn(x, order=Rational(1, 3)).series_expansion(x, up_to=1, side="right")
    coefficient = germ.coefficient_of(power=x**Rational(-1, 3))
    rect = coefficient.numeric(bits=16).enclosure
    assert exact("0").element_of(rect.real).always()
    assert exact(imaginary).element_of(rect.imaginary).always()


def test_cylindrical_j_reflects_negative_integer_order_exactly():
    x = Symbol("cylindrical_order_reflection_x")
    assert special.bessel_first_kind(x, order=-3) == -special.bessel_first_kind(x, order=3)
    assert special.bessel_first_kind(0, order=0) == exact("1")
    assert special.bessel_first_kind(0, order=-3) == exact("0")


@pytest.mark.parametrize("fn,pole,constant", [
    (special.bessel_second_kind, "-4/pi", "-1/pi"),
    (special.modified_bessel_second_kind, "2", "-1/2"),
])
def test_cylindrical_second_kind_has_the_integer_order_polar_part(fn, pole, constant):
    from verin import Expression

    x = Symbol("cylindrical_second_kind_laurent_x")
    series = fn(x, order=2).series_expansion(x, up_to=0, side="right")
    assert series.coefficient_of(power=x**-2) == Expression.parse(pole)
    assert series.coefficient_of(power=x**0) == Expression.parse(constant)


@pytest.mark.parametrize("fn,sign,ref", [
    (special.bessel_second_kind, -1, "-1.0743757779660044749859913417857276583957748286184914662684405812"),
    (special.bessel_second_kind, 1, "0.51316206743376269919127995829463221211900382098282020792337513145"),
    (special.modified_bessel_second_kind, -1, "1.6876255256264092558967521776659360239702814145971283748403934781"),
    (special.modified_bessel_second_kind, 1, "-1.6121461811508589775327184465724683363786801901024426250002004151"),
])
def test_cylindrical_second_kind_keeps_both_fractional_origin_powers(fn, sign, ref):
    x = Symbol("cylindrical_second_kind_puiseux_x")
    series = fn(x, order=Rational(1, 3)).series_expansion(x, up_to=1, side="right")
    coefficient = series.coefficient_of(power=x**Rational(sign, 3))
    assert exact(ref).element_of(coefficient.numeric(bits=20).enclosure).always()


def test_y_negative_half_origin_germ_matches_the_sine_connection():
    from verin import Expression

    x = Symbol("cylindrical_y_negative_half_germ_x")
    y = special.bessel_second_kind(x, order=Rational(-1, 2))
    jet = y.series_expansion(x, up_to=1, side="right")
    # sqrt(2/(pi*x))*sin(x) starts with sqrt(2/pi)*sqrt(x).
    assert jet.coefficient_of(power=x**Rational(-1, 2)) == exact("0")
    actual = jet.coefficient_of(power=x**Rational(1, 2))
    expected = Expression.parse("sqrt(2/pi)")
    witness = exact("0.79788456080286535587989211986876373695")
    assert witness.element_of(actual.numeric(bits=20).enclosure).always()
    assert witness.element_of(expected.numeric(bits=20).enclosure).always()


def test_k_zero_has_the_normalized_logarithmic_germ():
    x = Symbol("cylindrical_k_zero_log_series_x")
    germ = special.modified_bessel_second_kind(x, order=0).series_expansion(x, up_to=0, side="right")
    # The log-plus-constant jet at x=1/2 evaluates to log(4) − γ.
    value = germ.without_big_o().substitute({x: Rational(1, 2)})
    reference = exact("0.80907869621835775822795215283395")
    assert reference.element_of(value.numeric(bits=20).enclosure).always()


@pytest.mark.parametrize("fn,order,elementary", [
    (special.bessel_first_kind, Rational(1, 2), "sqrt(2/pi)*sin(1)"),
    (special.bessel_second_kind, Rational(-1, 2), "sqrt(2/pi)*sin(1)"),
    (special.modified_bessel_first_kind, Rational(-1, 2), "sqrt(2/pi)*cosh(1)"),
    (special.modified_bessel_second_kind, Rational(1, 2), "sqrt(pi/2)*exp(-1)"),
    (special.bessel_first_kind, Rational(3, 2), "sqrt(2/pi)*(sin(1)-cos(1))"),
    (special.bessel_first_kind, Rational(-3, 2), "sqrt(2/pi)*(-cos(1)-sin(1))"),
    (special.bessel_second_kind, Rational(-3, 2), "sqrt(2/pi)*(cos(1)-sin(1))"),
    (special.modified_bessel_first_kind, Rational(-3, 2), "sqrt(2/pi)*(sinh(1)-cosh(1))"),
    (special.modified_bessel_second_kind, Rational(-5, 2), "7*sqrt(pi/2)*exp(-1)"),
])
def test_cylindrical_half_order_has_an_exact_elementary_value(fn, order, elementary):
    from verin import Expression

    equal = fn(1, order=order) == Expression.parse(elementary)
    assert equal


@pytest.mark.parametrize("fun,reference", [
    (special.bessel_first_kind, "0.3730383332861245753994656338151465876192456298613749028664322279585"),
    (special.bessel_second_kind, "-1.650948629592461391520478081864342302821558786404712515384269245344"),
    (special.modified_bessel_first_kind, "0.3792297321500994763513089093920236936806624165414787155595720559939"),
    (special.modified_bessel_second_kind, "2.128905140045967290379988647111117179477089388729696573342628008386"),
])
def test_half_order_encloses_the_value_when_the_rational_scaling_is_square(fun, reference):
    # Independent mpmath at 90 digits. The positive prefactors at 2/9
    # contain square rational scales 9 (J, Y, I) and 9/4 (K).
    enclosure = fun(Rational(2, 9), order=Rational(1, 2)).numeric(bits=20).enclosure
    assert exact(reference).element_of(enclosure).always()


@pytest.mark.parametrize("fn,grows", [
    (special.bessel_first_kind, False),
    (special.bessel_second_kind, False),
    (special.modified_bessel_first_kind, True),
    (special.modified_bessel_second_kind, False),
    (special.hankel_first_kind, False),
    (special.hankel_second_kind, False),
    (special.spherical_bessel_first_kind, False),
    (special.spherical_bessel_second_kind, False),
])
def test_bessel_families_have_their_fixed_order_positive_ray_limits(fn, grows):
    from verin import infinity

    x = Symbol("bessel_ray_x", domain=Reals)
    assert fn(x, order=Rational(1, 4)).limit(x, to=infinity) == (infinity if grows else exact("0"))


@pytest.mark.parametrize("fun,order,vary_x,reference", [
    (special.bessel_first_kind, Rational(1, 4), False,
     "-1.193252928061363578900453314094549560000506194171140586675678117"),
    (special.modified_bessel_first_kind, 0, True,
     "-2.145246936933735234563367868820119077887162711976006415032302176"),
    (special.bessel_first_kind, -1, False,
     "8.185342278658728083379993464158460293907994569681120744604214144"),
    (special.modified_bessel_first_kind, Rational(-3, 2), False,
     "13.47640274459046802678724555918473897994043070259510279850979399"),
])
def test_first_kind_order_derivative_encloses_reference(fun, order, vary_x, reference):
    t = Symbol("bessel_order_partial_t", domain=Reals)
    quarter = Rational(1, 4)
    eighth = Rational(1, 8)
    derivative = (fun(t, order=t - eighth) if vary_x else fun(quarter, order=t)).derivative(t)
    enclosure = derivative.substitute({t: eighth if vary_x else order}).numeric(bits=12).enclosure
    assert exact(reference).element_of(enclosure).always()


def test_j_order_derivative_at_zero_order_obeys_reflection():
    from verin import Expression

    order = Symbol("bessel_reflection_order", domain=Reals)
    x = 1
    partial = special.bessel_first_kind(x, order=order).derivative(order)
    # Differentiating the connection with J_{-order} at order zero gives
    # ∂J_order(x)/∂order = π Y_0(x)/2 there.
    expected = Expression.parse("pi") * special.bessel_second_kind(x, order=0) / 2
    shifted_residual = 1 + partial.substitute({order: 0}) - expected
    assert exact("1").element_of(shifted_residual.numeric(bits=8).enclosure).always()


@pytest.mark.parametrize("fn,order,reference", [
    (special.bessel_second_kind, -2,
     "9.393966751100581193393682281508784313071835684882124806924000603"),
    (special.bessel_second_kind, Rational(1, 4),
     "-1.054654439362878299303674723698750647370977584615883084804347418"),
    (special.modified_bessel_second_kind, 1,
     "1.848838142455331723563848335060433979077536623907059369630039481"),
    (special.modified_bessel_second_kind, Rational(1, 4),
     "0.2917429726629966185642148781951130053953987515827781036269657048"),
    (special.spherical_bessel_second_kind, 0,
     "-1.512967130791791490459180811527255522631691001967180598337199633"),
])
def test_second_kind_order_derivative_encloses_reference(fn, order, reference):
    t = Symbol("second_kind_order_t", domain=Reals)
    d = fn(Rational(1, 2), order=t).derivative(t).substitute({t: order})
    assert exact(reference).element_of(d.numeric(bits=12).enclosure).always()


def test_integer_k_order_derivative_has_the_reflection_sign():
    t = Symbol("modified_bessel_order_reflection", domain=Reals)
    x = Rational(1, 2)
    d = special.modified_bessel_second_kind(x, order=t).derivative(t)
    # K has an even order reflection, and ∂K/∂ν at ν=1 is K₀(x)/x.
    residual = 1 + d.substitute({t: -1}) + special.modified_bessel_second_kind(x, order=0) / x
    assert exact("1").element_of(residual.numeric(bits=8).enclosure).always()


def test_hankel_order_derivative_encloses_both_components_at_integer_order():
    t = Symbol("hankel_order_t", domain=Reals)
    d = special.hankel_second_kind(Rational(1, 2), order=t).derivative(t).substitute({t: 0})
    rect = d.numeric(bits=12).enclosure
    assert exact("-0.6982483937838541947782832429240618143010378701068056439582798109").element_of(rect.real).always()
    assert exact("1.474144926021783584241760245878163763476720478253377238207741686").element_of(rect.imaginary).always()


def test_spherical_chain_rule_keeps_both_varying_arguments():
    t = Symbol("spherical_order_t", domain=Reals)
    half = Rational(1, 2)
    d = special.spherical_bessel_first_kind(t, order=t - half).derivative(t).substitute({t: half})
    reference = exact("-1.499548925016015773740901225326910971107742824701824638462485243")
    assert reference.element_of(d.numeric(bits=12).enclosure).always()
