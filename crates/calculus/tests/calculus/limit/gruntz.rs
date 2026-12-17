//! Gruntz's algorithm: the evaluation examples of Gruntz's thesis
//! (pp. 122-123; the items of SymPy's `test_gruntz_evaluation`), with the
//! values the thesis states.

use cedar::*;

use super::limit;

#[test]
fn nested_exponentials_cancel_to_a_constant() {
    // 8.1
    assert_eq!(
        limit("exp(x)*(exp(1/x - exp(-x)) - exp(1/x))", "infinity"),
        "-1"
    );
}

/// Thesis items Cedar decides, with the stated values (8.5, 8.12, and 8.14
/// need exponents that are not rational, or a sign Cedar cannot read yet).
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
    ("8.13", "x/log(x**(log(x**(log(2)/log(x)))))", "∞"),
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
#[ignore = "slow: sixteen nested Gruntz limits, about 20 ms"]
fn the_thesis_evaluation_examples() {
    for (item, input, expected) in THESIS {
        assert_eq!(limit(input, "infinity"), *expected, "item {item}");
    }
}

#[test]
fn items_with_irrational_exponents_stay_unevaluated() {
    // 8.12: (3^x + 5^x)^(1/x) → 5 needs ω^(log 5/log 3) in the expansion.
    assert_eq!(
        limit("(3**x + 5**x)**(1/x)", "infinity"),
        "limit((3^x + 5^x)^(1/x), x, ∞)"
    );
}
