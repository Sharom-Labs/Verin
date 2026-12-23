"""Principal branches, fixed-shape derivatives and required keywords."""

import pytest

from verin import Expression, I, Symbol, Undefined, exact, special


@pytest.mark.parametrize("fun", [special.gamma_lower, special.gamma_upper])
def test_shape_must_be_named(fun):
    with pytest.raises(TypeError):
        fun(2)
    with pytest.raises(TypeError):
        fun(2, 1)


# Independently computed with mpmath 1.3.0 at 75 decimal digits.
@pytest.mark.parametrize("fun, argument, shape, value", [
    (special.gamma_lower, 2, exact("0.5"), "1.691806732945198336509541410319840"),
    (special.gamma_upper, 2, exact("0.5"), "0.080647117960317690788626073021306"),
    (special.gamma_lower, exact("0.5"), exact("-1.25"), "3.224282368772412074914854929728487962993335906836689135004"),
    (special.gamma_lower, -1, 3, "-0.718281828459045235360287471352662"),
    (special.gamma_upper, -1, 3, "2.718281828459045235360287471352662"),
])
def test_incomplete_gamma_encloses_real_values(fun, argument, shape, value):
    interval = fun(argument, s=shape).numeric(bits=40).enclosure
    assert exact(value).element_of(interval).always()


@pytest.mark.parametrize("fun, re, im", [
    (special.gamma_lower, "-0.418836346833623263046090644868010", "0.341117001273863323332900183841318"),
    (special.gamma_upper, "1.201380432683303232947926242352898", "-0.410186237864285122631440050051681"),
])
def test_incomplete_gamma_encloses_complex_values(fun, re, im):
    shape = exact("1.25") + I / 2
    argument = -1 + 3 * I / 4
    rect = fun(argument, s=shape).numeric(bits=36).enclosure
    assert exact(re).element_of(rect.real).always()
    assert exact(im).element_of(rect.imaginary).always()


# mpmath 1.4.1 gammainc, using 100 digits. A path with real part
# 5000 is beyond the direct subdivision and defining-series bounds.
@pytest.mark.parametrize("function, re, im", [
    (special.gamma_upper, "8.69445356121647075237308069696848969113822300760417220894935e-2172",
     "2.69613354826518722469212459813110483041491768282222466179610e-2171"),
    (special.gamma_lower, "0.782544085849679969901835597484888172612757511945469723923658",
     "-0.069069236590421799298539866210363292967794619087404672905861"),
])
def test_incomplete_gamma_encloses_a_far_complex_tail(function, re, im):
    rect = function(5000 + 3*I, s=exact("1.25") + I/2).numeric(bits=24).enclosure
    assert exact(re).element_of(rect.real).always()
    assert exact(im).element_of(rect.imaginary).always()


@pytest.mark.parametrize("fun, sign", [(special.gamma_lower, ""), (special.gamma_upper, "-")])
def test_positive_integer_shape_has_no_cut(fun, sign):
    x = Symbol("x")
    assert fun(x, s=2).derivative(x) == Expression.parse(f"{sign}x*exp(-x)")


def test_lower_incomplete_gamma_shape_pole_is_not_finite():
    with pytest.raises(Undefined):
        special.gamma_lower(1, s=0).numeric(bits=40)


@pytest.mark.parametrize("shape, expected", [
    ("1/2", "sqrt(pi)"),
    ("5", "24"),
    ("1 + I", "gamma_function(1 + I)"),
])
def test_incomplete_gamma_at_zero_uses_the_convergent_endpoint(shape, expected):
    assert special.gamma_lower(0, s=Expression.parse(shape)) == Expression.parse("0")
    assert special.gamma_upper(0, s=Expression.parse(shape)) == Expression.parse(expected)


def test_incomplete_gamma_numeric_endpoint_encloses_the_integral():
    half = exact("0.5")
    lower = special.gamma_lower(0, s=half).numeric(bits=40).enclosure
    upper = special.gamma_upper(0, s=half).numeric(bits=40).enclosure
    assert exact("0").element_of(lower).always()
    assert exact("1.772453850905516027298167483341145182797549456122387128214").element_of(upper).always()


@pytest.mark.parametrize("function, constant, cubic", [
    (special.gamma_lower, 0, "1/3"),
    (special.gamma_upper, 2, "-1/3"),
])
def test_incomplete_gamma_integer_shapes_have_an_entire_series(function, constant, cubic):
    x = Symbol("incomplete_gamma_series_x")
    germ = function(x, s=3).series_expansion(x, up_to=3)
    assert germ.without_big_o() == constant + Expression.parse(cubic) * x**3


@pytest.mark.parametrize("function, expected", [
    (special.gamma_lower, "2*sqrt(incomplete_gamma_branch_x)-2/3*incomplete_gamma_branch_x^(3/2)"),
    (special.gamma_upper, "sqrt(pi)-2*sqrt(incomplete_gamma_branch_x)+2/3*incomplete_gamma_branch_x^(3/2)"),
])
def test_incomplete_gamma_half_shape_has_a_right_puiseux_series(function, expected):
    x = Symbol("incomplete_gamma_branch_x")
    germ = function(x, s=exact("0.5")).series_expansion(x, up_to=2, side="right")
    assert germ.without_big_o() == Expression.parse(expected)


@pytest.mark.parametrize("shape", [0, -1])
def test_upper_gamma_nonpositive_integer_shape_keeps_the_origin_logarithm(shape):
    from verin import Reals, log

    x = Symbol("upper_gamma_singular_x", domain=Reals)
    germ = special.gamma_upper(x, s=shape).series_expansion(x, up_to=0, side="right")
    digamma_one = special.polygamma(1, order=0)
    expected = digamma_one - log(x) if shape == 0 else log(x) - digamma_one - 1
    log_matches = germ.coefficient_of(power=x**0) == expected
    pole_matches = shape == 0 or germ.coefficient_of(power=x**-1) == exact("1")
    assert log_matches and pole_matches


@pytest.mark.parametrize("function, shape, expected", [
    (special.gamma_upper, "0", "0"),
    (special.gamma_lower, "1/2", "sqrt(pi)"),
])
def test_incomplete_gamma_limits_on_the_positive_ray(function, shape, expected):
    from verin import infinity

    x = Symbol("incomplete_gamma_tail_x")
    assert function(x, s=Expression.parse(shape)).limit(x, to=infinity) == Expression.parse(expected)


# mpmath 1.4.1 at 90 digits, integrating t*exp(-t)*log(t) independently
# on (0, 1/4) and (1/4, infinity); cross-checked with shape differentiation.
@pytest.mark.parametrize("function, reference", [
    (special.gamma_lower, "-0.0507401649071212521038410430337862093800928233783165683278564390640041157698"),
    (special.gamma_upper, "0.473524500005588391497328952951383778337933487438392969522089204179136388992"),
])
def test_incomplete_gamma_differentiates_the_shape_at_fixed_argument(function, reference):
    a = Symbol("incomplete_gamma_partial_shape")
    df = function(exact("0.25"), s=a).derivative(a)
    assert exact(reference).element_of(df.substitute({a: 2}).numeric(bits=24).enclosure).always()
    cut = function(-1, s=a).derivative(a)
    with pytest.raises(Undefined):
        cut.substitute({a: 2}).numeric(bits=24)


# Independently integrate the shape partial at x=a=2 and add/subtract
# the moving-boundary term 2*exp(-2), mpmath 1.4.1 at 90 working digits.
@pytest.mark.parametrize("function, reference", [
    (special.gamma_lower, "0.22779729760979956016366221945063985550640860719979908341637851124845"),
    (special.gamma_upper, "0.19498703748866757922982569046695771345143205686027731777785425386668"),
])
def test_incomplete_gamma_chain_rule_when_argument_and_shape_vary(function, reference):
    x = Symbol("incomplete_gamma_total_derivative_x")
    df = function(x, s=x).derivative(x).substitute({x: 2})
    assert exact(reference).element_of(df.numeric(bits=20).enclosure).always()


# mpmath 1.4.1, differentiating gammainc at 90 decimal digits.
@pytest.mark.parametrize("shape, argument, real, imaginary", [
    (0, exact("0.5"),
     "-0.02973029581867986215935568175686014061618345204177122230964461052", None),
    (-1, exact("0.5"),
     "-0.1578120129381650341169362524345340083158028450903636013723657682", None),
    (-2, 1 + I/4,
     "0.03732799002482982354666185570101703550761894288936225557283011649",
     "-0.007089130080861844092832563537775494880746307717648379125678210219"),
])
def test_upper_gamma_shape_derivative_encloses_the_removable_values(shape, argument, real, imaginary):
    s = Symbol("upper_gamma_shape_partial")
    derivative = special.gamma_upper(argument, s=s).derivative(s).substitute({s: shape})
    enclosure = derivative.numeric(bits=18).enclosure
    if imaginary is None:
        assert exact(real).element_of(enclosure).always()
    else:
        assert exact(real).element_of(enclosure.real).always()
        assert exact(imaginary).element_of(enclosure.imaginary).always()


# Independent horizontal-ray quadrature at 95 decimal digits, with the
# dominant z**(a-1)*exp(-z) factor scaled out before taking the reference.
@pytest.mark.parametrize("shape,z,real,imaginary", [
    (0, 4096, "8.3159804148892235073506380299761015374813877771453006912168413434", None),
    (-2, 4096, "8.3119237189811442139638753520212859820364672950005633987239671722", None),
    (-2, 512 + 2*I, "6.2039895336773973399059937353252382682454586161979320908051487717",
     "0.0040166779564747246598232599417842586993560914557027864363172908221"),
])
def test_upper_gamma_shape_derivative_encloses_the_right_tail(shape, z, real, imaginary):
    from verin import exp

    s = Symbol("upper_gamma_shape_tail_partial")
    derivative = special.gamma_upper(z, s=s).derivative(s).substitute({s: shape})
    enclosure = (exp(z)*z**(1-shape)*derivative).numeric(bits=18).enclosure
    if imaginary is None:
        assert exact(real).element_of(enclosure).always()
    else:
        assert exact(real).element_of(enclosure.real).always()
        assert exact(imaginary).element_of(enclosure.imaginary).always()


def test_upper_gamma_shape_tail_satisfies_the_adjacent_shape_identity():
    from verin import exp, log

    s = Symbol("upper_gamma_shape_tail_recurrence")
    z = 4096
    derivative = special.gamma_upper(z, s=s).derivative(s)
    near = derivative.substitute({s: -2})
    adjacent = derivative.substitute({s: -1})
    value = special.gamma_upper(z, s=-2)
    # Differentiate U(a+1,z)=a U(a,z)+z**a exp(-z), then scale.
    shifted = 1 + exp(z)*z**2*(adjacent - value + 2*near) - log(z)
    assert exact("1").element_of(shifted.numeric(bits=10).enclosure).always()


def test_upper_gamma_shape_derivative_respects_the_adjacent_shape_identity():
    from verin import exp

    s = Symbol("upper_gamma_shape_recurrence")
    derivative = special.gamma_upper(1, s=s).derivative(s)
    # At x=1 the logarithmic derivative of x^s vanishes. The differentiated
    # recurrence gives U′(0,1)+U′(−1,1)=e^−1−E1(1). Use stored
    # references for E1 and the adjacent partial (mpmath, 90 digits).
    e1 = exact("0.219383934395520273677163775460121649031047293406908207577978")
    adjacent = exact("0.097843197216670179325537789045280082769582269530265765574421")
    residual = 1 + derivative.substitute({s: -1}) - exp(-1) + e1 + adjacent
    assert exact("1").element_of(residual.numeric(bits=10).enclosure).always()


def test_substituting_shape_resolves_the_argument_cut():
    x = Symbol("x")
    shape = Symbol("gamma_shape")
    derivative = special.gamma_upper(x, s=shape).derivative(x)
    assert derivative.substitute({x: -1, shape: 2}) == Expression.parse("exp(1)")
    half = exact("0.5")
    assert derivative.substitute({x: 1, shape: half}) == Expression.parse("-exp(-1)")
    with pytest.raises(Undefined):
        derivative.substitute({x: -1, shape: half})


@pytest.mark.parametrize("fn", [special.gamma_upper, special.gamma_lower])
def test_incomplete_gamma_fixed_integer_shape_is_continuous_across_the_negative_axis(fn):
    x = Symbol("gamma_integer_continuity_x")
    assert fn(x, s=2).limit(x, to=-2) == fn(-2, s=2)


def test_lower_gamma_coupled_shape_and_argument_have_their_regular_limit():
    t = Symbol("gamma_joint_continuity_t")
    assert special.gamma_lower(1 + t, s=2 + t).limit(t, to=0) == special.gamma_lower(1, s=2)


# This annulus lies beyond the old local chart but not in the right-tail
# chart. Independent normalized horizontal-ray quadrature used 100 digits.
@pytest.mark.parametrize("shape,z,real,imaginary", [
    (0, 18, "2.792999504435877562019099534493804407112563875775615349741393241", None),
    (-1, -18 + 2*I, "3.149826039672962358951333373646141334301009793323052721089483346",
     "3.47501741398058451583329746612398319631992456563639538368616723"),
])
def test_upper_gamma_shape_derivative_encloses_the_middle_annulus(shape, z, real, imaginary):
    from verin import exp

    s = Symbol("upper_gamma_middle_shape")
    partial = special.gamma_upper(z, s=s).derivative(s).substitute({s: shape})
    box = (exp(z)*z**(1-shape)*partial).numeric(bits=16).enclosure
    if imaginary is None:
        assert exact(real).element_of(box).always()
    else:
        assert exact(real).element_of(box.real).always()
        assert exact(imaginary).element_of(box.imaginary).always()


@pytest.mark.parametrize("fun,shape,reference", [
    (special.gamma_lower, "1/2", "0.0607283376210163019838208904266302091636166634843110027015322952"),
    (special.gamma_upper, "1/2", "-0.0607283376210163019838208904266302091636166634843110027015322952"),
    (special.gamma_upper, "-1", "-0.104678346736300413573637751716450318654352122416308820892169656"),
])
def test_incomplete_gamma_regular_argument_jet_encloses_cubic_coefficient(fun, shape, reference):
    # mpmath at 90 digits: differentiate three times at 3/2 and divide by 3!.
    x = Symbol("incomplete_gamma_regular_argument_x")
    at = Expression.parse("3/4")
    jet = fun(2*x, s=Expression.parse(shape)).series_expansion(x, at=at, up_to=3)
    cubic = jet.coefficient_of(power=(x - at)**3) / 8
    assert exact(reference).element_of(cubic.numeric(bits=16).enclosure).always()


def test_incomplete_gamma_regular_argument_jets_cancel_in_the_complement():
    x = Symbol("incomplete_gamma_regular_complement_x")
    at = Expression.parse("3/2")
    shape = Expression.parse("1/2")
    upper = special.gamma_upper(x, s=shape).series_expansion(x, at=at, up_to=2)
    lower = special.gamma_lower(x, s=shape).series_expansion(x, at=at, up_to=2)
    quadratic = (x - at)**2
    assert upper.coefficient_of(power=quadratic) + lower.coefficient_of(power=quadratic) == exact("0")
