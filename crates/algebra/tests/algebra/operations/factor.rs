use crate::support::*;

#[test]
fn univariate_polynomials_factor_into_irreducibles() {
    assert_eq!(after("x**2-1", factor), "(x - 1)·(x + 1)");
    assert_eq!(after("x**4-1", factor), "(x - 1)·(x + 1)·(x² + 1)");
    assert_eq!(after("x**3-3*x**2+3*x-1", factor), "(x - 1)³");
}

#[test]
fn the_rational_constant_comes_out_front() {
    assert_eq!(after("2*x**2-2", factor), "2·(x - 1)·(x + 1)");
    assert_eq!(after("x**2/2-1/2", factor), "(x - 1)·(x + 1)/2");
    assert_eq!(after("-x**2+1", factor), "-(x - 1)·(x + 1)");
}

#[test]
fn rational_functions_factor_and_cancel_with_a_guard() {
    assert_eq!(after("(x**2-1)/(x+1)", factor), "x - 1  (x + 1 ≠ 0)");
}

#[test]
fn multivariate_polynomials_split_by_content_and_square_free_parts() {
    assert_eq!(after("x**2*y - y", factor), "y·(x - 1)·(x + 1)");
    assert_eq!(after("x**2+2*x*y+y**2", factor), "(x + y)²");
}

#[test]
fn multivariate_square_free_parts_are_not_split_further() {
    // Full multivariate factorization is not implemented yet.
    assert_eq!(after("x**2-y**2", factor), "-y² + x²");
}

#[test]
fn generators_factor_like_variables() {
    assert_eq!(after("sin(x)**2-1", factor), "(sin(x) - 1)·(sin(x) + 1)");
}

#[test]
fn constants_stay_numbers() {
    assert_eq!(after("6", factor), "6");
    assert_eq!(after("0", factor), "0");
}
