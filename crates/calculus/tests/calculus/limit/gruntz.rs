//! Gruntz's algorithm: the evaluation examples of Gruntz's thesis
//! (pp. 122-123; the items of SymPy's `test_gruntz_evaluation`), with the
//! values the thesis states.

use super::limit;

#[test]
fn nested_exponentials_cancel_to_a_constant() {
    // 8.1
    assert_eq!(
        limit("exp(x)*(exp(1/x - exp(-x)) - exp(1/x))", "infinity"),
        "-1"
    );
}

/// The other thesis items, with the stated values.
const THESIS: &[(&str, &str, &str)] = &[
    (
        "8.2",
        "exp(x)*(exp(1/x + exp(-x) + exp(-x**2)) - exp(1/x - exp(-exp(x))))",
        "1",
    ),
    ("8.3", "exp(exp(x - exp(-x))/(1 - 1/x)) - exp(exp(x))", "∞"),
    (
        "8.6",
        "exp(exp(exp(x))) / exp(exp(exp(x - exp(-exp(x)))))",
        "∞",
    ),
    (
        "8.7",
        "exp(exp(exp(x))) / exp(exp(exp(x - exp(-exp(exp(x))))))",
        "1",
    ),
    ("8.8", "exp(exp(x)) / exp(exp(x - exp(-exp(exp(x)))))", "1"),
    (
        "8.9",
        "log(x)**2 * exp(sqrt(log(x))*(log(log(x)))**2 * exp(sqrt(log(log(x))) * (log(log(log(x))))**3)) / sqrt(x)",
        "0",
    ),
    (
        "8.10",
        "(x*log(x)*(log(x*exp(x) - x**2))**2) / (log(log(x**2 + 2*exp(exp(3*x**3*log(x))))))",
        "1/3",
    ),
    (
        "8.11",
        "(exp(x*exp(-x)/(exp(-x) + exp(-2*x**2/(x + 1)))) - exp(x))/x",
        "-exp(2)",
    ),
    ("8.12", "(3**x + 5**x)**(1/x)", "5"),
    ("8.13", "x/log(x**(log(x**(log(2)/log(x)))))", "∞"),
    (
        "8.14",
        "exp(exp(2*log(x**5 + x)*log(log(x)))) / exp(exp(10*log(x)*log(log(x))))",
        "∞",
    ),
    (
        "8.15",
        "exp(exp(5/2*x**(-5/7) + 21/8*x**(6/11) + 2*x**(-8) + 54/17*x**(49/45)))**8 / log(log(-log(4/3*x**(-5/14))))**(7/6)",
        "∞",
    ),
    (
        "8.16",
        "(exp(4*x*exp(-x)/(1/exp(x) + 1/exp(2*x**2/(x + 1)))) - exp(x)) / exp(x)**4",
        "1",
    ),
    (
        "8.17",
        "exp(x*exp(-x)/(exp(-x) + exp(-2*x**2/(x + 1))))/exp(x)",
        "1",
    ),
    (
        "8.19",
        "log(x)*(log(log(x) + log(log(x))) - log(log(x))) / (log(log(x) + log(log(log(x)))))",
        "1",
    ),
    (
        "8.20",
        "exp((log(log(x + exp(log(x)*log(log(x)))))) / (log(log(log(exp(x) + x + log(x))))))",
        "ℯ",
    ),
    ("another", "exp(exp(exp(x + exp(-x)))) / exp(exp(x))", "∞"),
];

#[test]
#[ignore = "slow: eighteen nested Gruntz limits, about 25 ms"]
fn the_thesis_evaluation_examples() {
    for (item, input, expected) in THESIS {
        assert_eq!(limit(input, "infinity"), *expected, "item {item}");
    }
}

#[test]
fn exponents_that_are_not_rational() {
    // 2^x = ω^(log 2/log 3) against ω^-1 = 3^x.
    assert_eq!(limit("(2**x + 3**x)/3**x", "infinity"), "1");
}

#[test]
#[ignore = "slow: about 1.5 ms"]
fn thesis_item_with_two_exponential_bases() {
    // 8.12: 3^x = ω^(log 3/log 5) against ω^-1 = 5^x.
    assert_eq!(limit("(3**x + 5**x)**(1/x)", "infinity"), "5");
    assert_eq!(limit("exp(x*log(3))", "infinity"), "∞");
}

#[test]
fn signs_of_constants_from_enclosures() {
    // log 3 - 1 > 0 and log 2 - 1 < 0 decide the direction.
    assert_eq!(limit("exp(x*(log(3) - 1))", "infinity"), "∞");
    assert_eq!(limit("exp(x*(log(2) - 1))", "infinity"), "0");
}
