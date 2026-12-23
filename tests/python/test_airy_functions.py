"""The initial values of the two entire Airy solutions."""

import pytest

from verin import I, Reals, Symbol, exact, special


# Decimal references: mpmath 1.4.1 at 75 digits, rounded to 62 significant digits.

@pytest.mark.parametrize("fun,ref", [
    (special.airy_ai, "0.35502805388781723926006318600418317639797917419917724058332651"),
    (special.airy_bi, "0.61492662744600073515092236909361355359472818864859650504087875"),
])
def test_airy_initial_value(fun, ref):
    assert exact(ref).element_of(fun(0).numeric(bits=16).enclosure).always()


@pytest.mark.parametrize("fun,ref", [
    (special.airy_ai, "-0.25881940379280679840518356018920396347909113835493458221000181"),
    (special.airy_bi, "0.44828835735382635791482371039882839086622679921226206108280878"),
])
def test_airy_initial_slope(fun, ref):
    x = Symbol("airy_x", domain=Reals)
    value = fun(x).derivative(x).substitute({x: 0}).numeric(bits=16).enclosure
    assert exact(ref).element_of(value).always()


@pytest.mark.parametrize("fn", [special.airy_ai, special.airy_bi])
def test_airy_maclaurin_germ_satisfies_the_differential_equation(fn):
    x = Symbol("airy_maclaurin_x")
    polynomial = fn(x).series_expansion(x, up_to=6).without_big_o()
    discrepancy = polynomial.derivative(x).derivative(x) - x * polynomial
    assert discrepancy.series_expansion(x, up_to=4).without_big_o() == exact("0")


def test_airy_ai_encloses_tiny_positive_tail_without_cancellation():
    # mpmath at 90 decimal digits.
    reference = exact("2.6344821520881844895505525695264981561357699671812769776961258611488912362e-291")
    assert reference.element_of(special.airy_ai(100).numeric(bits=24).enclosure).always()


def test_airy_is_continuous_at_nonzero_finite_arguments():
    x = Symbol("airy_finite_limit_x")
    assert special.airy_ai(x).limit(x, to=-4) == special.airy_ai(-4)


@pytest.mark.parametrize("fn,grows", [(special.airy_ai, False), (special.airy_bi, True)])
def test_airy_positive_ray_distinguishes_decaying_and_growing_solutions(fn, grows):
    from verin import infinity

    x = Symbol("airy_ray_x", domain=Reals)
    assert fn(2*x).limit(x, to=infinity) == (infinity if grows else exact("0"))


@pytest.mark.parametrize("fn", [special.airy_ai, special.airy_bi])
def test_airy_regular_center_uses_the_local_ode(fn):
    x = Symbol("airy_regular_center_x")
    germ = fn(x).series_expansion(x, at=2, up_to=2)
    # At x=2 the quadratic Taylor coefficient is y''(2)/2 = y(2).
    assert germ.coefficient_of(power=(x - 2)**2) == fn(2)


@pytest.mark.parametrize("fn", [special.airy_ai, special.airy_bi])
def test_airy_oscillatory_negative_ray_decays(fn):
    from verin import infinity

    x = Symbol("airy_negative_ray_x", domain=Reals)
    assert fn(-x).limit(x, to=infinity) == exact("0")


@pytest.mark.parametrize("fn,reference", [
    (special.airy_ai, "0.1767533932395528780908310879654717000698993679103734768463025339"),
    (special.airy_bi, "0.02427388768016013160566747288634683500427504974728190557394945529"),
])
def test_airy_negative_tail_encloses_oscillatory_reference(fn, reference):
    # mpmath at 90 decimal digits, rounded to 64 significant digits.
    assert exact(reference).element_of(fn(-100).numeric(bits=16).enclosure).always()


def test_airy_bi_encloses_large_positive_tail():
    # mpmath at 90 decimal digits, rounded to 64 significant digits.
    reference = exact("6.041223996670201399005265070182359278907776049138738619550857341e+288")
    assert reference.element_of(special.airy_bi(100).numeric(bits=24).enclosure).always()


# Independent Airy derivatives evaluated by mpmath at 95 digits.
@pytest.mark.parametrize("fun,point,real,imaginary", [
    (special.airy_ai, 100, "-2.635140361604409933602875228699259810634773855010814582257534616e-290", None),
    (special.airy_bi, 200, "1.738555901847287444820683570212580037987337640387223171194360379e+819", None),
    (special.airy_ai, -100, "-0.242297031660583805399050264965739917001246177217385406523493826", None),
    (special.airy_bi, -100, "1.767594893234060932435289318653170888692186830929581663511684703", None),
    (special.airy_ai, 64 + 8*I, "-1.299322507266207470677083294269638941389945076835307490126388947e-148",
     "3.141802166802985706490715449225107147310098092e-148"),
])
def test_airy_tail_slope_encloses_the_derivative(fun, point, real, imaginary):
    x = Symbol("airy_tail_slope_x")
    derivative = fun(x).derivative(x).substitute({x: point})
    enclosure = derivative.numeric(bits=16).enclosure
    if imaginary is None:
        assert exact(real).element_of(enclosure).always()
    else:
        assert exact(real).element_of(enclosure.real).always()
        assert exact(imaginary).element_of(enclosure.imaginary).always()


def test_airy_positive_tail_slopes_satisfy_the_wronskian():
    from verin import Expression

    x = Symbol("airy_wronskian_x", domain=Reals)
    ai, bi = special.airy_ai(x), special.airy_bi(x)
    wronskian = Expression.parse("pi")*(ai*bi.derivative(x) - bi*ai.derivative(x))
    enclosure = wronskian.substitute({x: 100}).numeric(bits=12).enclosure
    assert exact("1").element_of(enclosure).always()
