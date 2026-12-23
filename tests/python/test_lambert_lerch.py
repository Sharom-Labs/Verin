"""Numerical real Lambert branches and the convergent Lerch branch."""

import pytest

from verin import I, PrecisionNotReached, Rational, Reals, Symbol, exact, exp, lambert_w, log, special


@pytest.mark.parametrize("w,k", [(2, 0), (-2, -1)])
def test_real_lambert_branches_invert_the_forward_map(w, k):
    value = lambert_w(w * exp(w), branch=k).numeric(bits=12).enclosure
    assert Rational(w, 1).element_of(value).always()


@pytest.mark.parametrize("z,k", [(1, 1), (-1, 0)])
def test_lambert_does_not_certify_outside_implemented_branches(z, k):
    with pytest.raises(PrecisionNotReached):
        lambert_w(z, branch=k).numeric(bits=12)


def test_lambert_derivative_includes_the_removable_origin():
    x = Symbol("lambert_x", domain=Reals)
    slope = lambert_w(x).derivative(x).substitute({x: 0}).numeric(bits=12).enclosure
    assert Rational(1, 1).element_of(slope).always()


# The second value is an independent mpmath 1.4.1 reference (75 digits).
@pytest.mark.parametrize("s,a,reference", [
    (0, 3, Rational(8, 7)),
    (2, 1, exact("1.0331188808796272453514824347568755889881754970572626250606065463")),
])
def test_lerch_certifies_values_in_the_open_disk(s, a, reference):
    enclosure = special.lerch_transcendent(Rational(1, 8), s=s, a=a).numeric(bits=12).enclosure
    assert reference.element_of(enclosure).always()


@pytest.mark.parametrize("z,s,a", [(1, 1, 2), (0, 2, -1)])
def test_lerch_declines_divergent_endpoint_and_unsupported_shift(z, s, a):
    with pytest.raises(PrecisionNotReached):
        special.lerch_transcendent(z, s=s, a=a).numeric(bits=12)


def test_lerch_argument_derivative_at_zero_is_the_linear_coefficient():
    x = Symbol("lerch_x", domain=Reals)
    slope = special.lerch_transcendent(x, s=2, a=2).derivative(x).substitute({x: 0})
    assert Rational(1, 9).element_of(slope.numeric(bits=12).enclosure).always()


def test_lerch_derivative_does_not_drop_a_varying_parameter():
    x = Symbol("lerch_varying_s_x")
    q = Rational(1, 4)
    direct = special.lerch_transcendent(q, s=x, a=2).derivative(x)
    chained = special.lerch_transcendent(q, s=2*x, a=2).derivative(x)
    assert chained.substitute({x: 1}) == 2*direct.substitute({x: 2})


def test_lerch_accepts_complex_shifts_in_the_right_half_plane():
    value = special.lerch_transcendent(0, s=1, a=1+I).numeric(bits=12).enclosure
    assert Rational(1, 2).element_of(value.real).always()
    assert Rational(-1, 2).element_of(value.imaginary).always()



def test_lambert_principal_origin_jet_is_the_local_inverse():
    x = Symbol("lambert_origin_jet_x")
    germ = lambert_w(x).series_expansion(x, up_to=3)
    assert germ.coefficient_of(power=x**3) == Rational(3, 2)


def test_lambert_regular_jet_inverts_the_forward_map_to_second_order():
    from verin import E

    t = Symbol("lambert_regular_principal_t")
    jet = lambert_w(E + t).series_expansion(t, up_to=2).without_big_o()
    forward = (jet * exp(jet)).series_expansion(t, up_to=2)
    first = forward.coefficient_of(power=t).numeric(bits=14).enclosure
    second = (1 + forward.coefficient_of(power=t**2)).numeric(bits=14).enclosure
    assert exact("1").element_of(first).always() and exact("1").element_of(second).always()


def test_lambert_regular_lower_jet_encloses_its_quadratic_coefficient():
    t = Symbol("lambert_regular_lower_t")
    jet = lambert_w(t - Rational(1, 4), branch=-1).series_expansion(t, up_to=2)
    coefficient = jet.coefficient_of(power=t**2).numeric(bits=14).enclosure
    # Independent mpmath, 90 decimal digits, for W_{-1}''(-1/4)/2.
    reference = exact("-3.706792365883180261782055753260605529054887750632548540556684918689")
    assert reference.element_of(coefficient).always()


@pytest.mark.parametrize("branch, sign", [(0, 1), (-1, -1)])
def test_lambert_branches_split_as_opposite_square_roots(branch, sign):
    from verin import E

    t = Symbol("lambert_branch_point_t")
    z = (t**2/2 - 1) / E
    germ = lambert_w(z, branch=branch).series_expansion(t, up_to=1, side="right")
    leading = germ.coefficient_of(power=t).numeric(bits=14).enclosure
    assert Rational(sign, 1).element_of(leading).always()


def test_lerch_origin_jet_includes_the_initial_term():
    x = Symbol("lerch_initial_jet_x")
    germ = special.lerch_transcendent(x, s=3, a=2).series_expansion(x, up_to=2)
    assert germ.coefficient_of(power=x**0) == Rational(1, 8)
    assert germ.coefficient_of(power=x**2) == Rational(1, 64)


def test_lerch_shift_derivative_at_origin_has_exact_slope():
    a = Symbol("lerch_shift_derivative_a")
    slope = special.lerch_transcendent(0, s=2, a=a).derivative(a)
    result = slope.substitute({a: 2}).numeric(bits=14).enclosure
    assert Rational(-1, 4).element_of(result).always()


def test_lambert_principal_grows_without_bound_on_the_positive_ray():
    from verin import infinity

    x = Symbol("lambert_tail_limit_x", domain=Reals)
    assert lambert_w(2*x).limit(x, to=infinity) == infinity


def test_lambert_real_lower_branch_is_continuous_inside_its_interval():
    x = Symbol("lambert_lower_limit_x", domain=Reals)
    q = Rational(-1, 4)
    value = lambert_w(x, branch=-1)
    assert value.limit(x, to=q) == lambert_w(q, branch=-1)


def test_lambert_lower_branch_diverges_at_the_left_side_of_zero():
    from verin import infinity

    x = Symbol("lambert_lower_origin_limit_x", domain=Reals)
    assert lambert_w(x, branch=-1).limit(x, to=0, side="left") == -infinity


def test_lerch_is_continuous_in_the_disk_at_a_positive_shift():
    x = Symbol("lerch_regular_limit_x")
    q = Rational(1, 4)
    value = special.lerch_transcendent(x, s=2, a=2)
    assert value.limit(x, to=q) == special.lerch_transcendent(q, s=2, a=2)


def test_lerch_encloses_the_order_derivative_for_a_complex_shift():
    # mpmath at 90 decimal digits, at s=3/4 and a=(10+i)/8.
    s = Symbol("lerch_complex_shift_order_s")
    function = special.lerch_transcendent((1 + I) / 8, s=s, a=(10 + I) / 8)
    value = function.derivative(s).substitute({s: Rational(3, 4)}).numeric(bits=16).enclosure
    enclosed_real = exact("-0.249353081085704658872294614696204687448117").element_of(value.real).always()
    enclosed_imaginary = exact("-0.143270346678310200816304663173416122535307").element_of(value.imaginary).always()
    assert enclosed_real and enclosed_imaginary


@pytest.mark.parametrize("center,reference", [
    (Rational(1, 8), "0.532190847301578663547101712716821136304326834879315472401460467255"),
    (Rational(-1, 8), "0.310628275290605448012508947360609723651076009702333458665024033438"),
])
def test_lerch_regular_germ_retains_the_shift(center, reference):
    # Independently differentiated and summed the defining disk series.
    x = Symbol("lerch_regular_jet_x")
    germ = special.lerch_transcendent(x, s=1, a=Rational(1, 2)).series_expansion(x, at=center, up_to=2)
    quadratic = germ.coefficient_of(power=(x-center)**2)
    assert exact(reference).element_of(quadratic.numeric(bits=12).enclosure).always()


def test_lerch_regular_germ_at_order_zero_matches_the_geometric_series():
    x = Symbol("lerch_geometric_jet_x")
    center = Rational(-1, 8)
    germ = special.lerch_transcendent(x, s=0, a=Rational(3, 2)).series_expansion(x, at=center, up_to=2)
    quadratic = germ.coefficient_of(power=(x-center)**2)
    # At order zero the defining series sums to 1/(1-x), independent of a.
    assert Rational(512, 729).element_of(quadratic.numeric(bits=12).enclosure).always()


@pytest.mark.parametrize("sign,reference", [
    (-1, "1.77245385090551602729816748334114518279754945612238712821380779"),
    (1, "-3.54490770181103205459633496668229036559509891224477425642761558"),
])
def test_lerch_endpoint_retains_the_fractional_singular_germ(sign, reference):
    x = Symbol("lerch_fractional_endpoint_x")
    s = 1 + Rational(sign, 2)
    jet = special.lerch_transcendent(1 - x, s=s, a=2).series_expansion(x, up_to=1, side="right")
    coefficient = jet.coefficient_of(power=x**Rational(sign, 2))
    assert exact(reference).element_of(coefficient.numeric(bits=16).enclosure).always()


@pytest.mark.parametrize("order,up_to,reference", [
    (1, 0, "-0.306852819440054690582767878541823431924499865639744745879319991"),
    (2, 1, "0.943294543416480218236214272562962094400149735233469248410776454"),
])
def test_lerch_endpoint_integer_pole_cancellation_matches_the_polylog_connection(order, up_to, reference):
    x = Symbol("lerch_logarithmic_endpoint_x")
    f = special.lerch_transcendent(1 - x, s=order, a=2)
    jet = f.series_expansion(x, up_to=up_to, side="right")
    value = jet.without_big_o().substitute({x: Rational(1, 2)})
    # For a=2, z² Phi(z,s,2) = Li_s(z) - z. Expand the known
    # logarithmic germs for Li_1 and Li_2 before evaluating the jet.
    assert exact(reference).element_of(value.numeric(bits=16).enclosure).always()


# Continuation values and order partial from mpmath at 90 digits.
@pytest.mark.parametrize("z,real,imaginary", [
    (-1, "0.525886877561904315051277280008141666848533621579942695684318847", None),
    (Rational(-1023, 1024), "0.526089005277487473572873645118549901616554972943879423432247075489", None),
    (-1 + I/8, "0.524507302011576531236160824784682120654417637336505184915227428",
     "0.025784770880524636196206121117999969158156387519123076899728242"),
])
def test_lerch_left_continuation_encloses_values(z, real, imaginary):
    value = special.lerch_transcendent(z, s=Rational(1, 2), a=Rational(5, 4))
    box = value.numeric(bits=12).enclosure
    if imaginary is None:
        assert exact(real).element_of(box).always()
    else:
        assert exact(real).element_of(box.real).always()
        assert exact(imaginary).element_of(box.imaginary).always()


def test_lerch_left_continuation_encloses_order_partial():
    s = Symbol("lerch_left_order_s")
    value = special.lerch_transcendent(-1, s=s, a=Rational(5, 4))
    slope = value.derivative(s).substitute({s: Rational(1, 2)})
    box = slope.numeric(bits=12).enclosure
    assert exact("0.030634915714328007587675736942966736972020820617723933736520067").element_of(box).always()


def test_lerch_at_minus_one_matches_its_log_connection():
    # Φ(−1,1,2) = 1 − log(2) by the alternating harmonic series.
    value = special.lerch_transcendent(-1, s=1, a=2)
    box = (value + log(2)).numeric(bits=12).enclosure
    assert exact("1").element_of(box).always()


def test_lerch_shift_derivative_uses_the_left_chart():
    from verin import Expression

    a = Symbol("lerch_left_shift_a")
    value = special.lerch_transcendent(-1, s=1, a=a)
    slope = value.derivative(a).substitute({a: 2})
    # −Φ(−1,2,2) = π²/12 − 1 by the alternating sum of reciprocal squares.
    box = (slope - Expression.parse("pi^2/12")).numeric(bits=12).enclosure
    assert exact("-1").element_of(box).always()


def test_lerch_exact_endpoints_use_the_defining_sum():
    assert special.lerch_transcendent(0, s=3, a=2) == Rational(1, 8)
    assert special.lerch_transcendent(1, s=2, a=1) == special.zeta_function(2)
    # At a=2 the inverse-square sum is π²/6 − 1.
    endpoint = special.lerch_transcendent(1, s=2, a=2)
    ref = exact("0.64493406684822643647241516664602518921894990120679843773555823")
    assert ref.element_of(endpoint.numeric(bits=16).enclosure).always()


def test_lerch_argument_derivative_uses_the_left_chart():
    from verin import Expression

    z = Symbol("lerch_left_argument")
    slope = special.lerch_transcendent(z, s=2, a=1).derivative(z).substitute({z: -1})
    # Φ(z,2,1)=Li₂(z)/z and Li₂(−1)=−π²/12, Li₁(−1)=−log(2).
    residual = 1 + slope - Expression.parse("pi^2/12") + log(2)
    assert exact("1").element_of(residual.numeric(bits=12).enclosure).always()
