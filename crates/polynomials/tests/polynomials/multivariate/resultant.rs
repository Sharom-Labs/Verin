//! Pseudo-division, subresultant sequences, resultants, and discriminants
//! in a main variable, checked against independent recomputation: the
//! pseudo-division identity, and Sylvester-matrix determinants of the
//! inputs specialized at integer points.

use verin_arithmetic::Integer;
use verin_polynomials::{MonomialOrder, MultivariateIntegerPolynomial, PolynomialError};

use crate::support::{Generator, MANY_CASES, expired_run, integer, product, run, sparse};

type Polynomial = MultivariateIntegerPolynomial;

/// Coefficients in `x` (variable 0), lowest first, of `p` with the other
/// variables set to `point` (one value per variable; entry 0 unused).
/// `length` keeps the formal degree when a leading coefficient vanishes.
fn specialize(p: &Polynomial, point: &[i64], length: usize) -> Vec<Integer> {
    let mut coefficients = vec![Integer::ZERO; length];
    for (monomial, coefficient) in p.terms() {
        let exponents = monomial.exponents();
        let mut value = coefficient.clone();
        for variable in 1..exponents.len() {
            let factor = integer(point[variable])
                .power(exponents[variable], &run())
                .unwrap();
            value = value.multiply(&factor, &run()).unwrap();
        }
        let power = exponents[0] as usize;
        coefficients[power] = coefficients[power].add(&value);
    }
    coefficients
}

fn degree_in_x(p: &Polynomial) -> Option<usize> {
    p.terms()
        .iter()
        .map(|(monomial, _)| monomial.exponents()[0] as usize)
        .max()
}

/// Determinant by fraction-free elimination (Bareiss).
fn determinant(mut matrix: Vec<Vec<Integer>>) -> Integer {
    let size = matrix.len();
    if size == 0 {
        return Integer::ONE;
    }
    let mut previous = Integer::ONE;
    let mut negate = false;
    for k in 0..size {
        if matrix[k][k].is_zero() {
            let Some(row) = (k + 1..size).find(|&row| !matrix[row][k].is_zero()) else {
                return Integer::ZERO;
            };
            matrix.swap(k, row);
            negate = !negate;
        }
        for i in k + 1..size {
            for j in k + 1..size {
                let value = matrix[i][j]
                    .multiply(&matrix[k][k], &run())
                    .unwrap()
                    .subtract(&matrix[i][k].multiply(&matrix[k][j], &run()).unwrap());
                let (quotient, rest) = value.divide_floor(&previous, &run()).unwrap();
                assert!(rest.is_zero());
                matrix[i][j] = quotient;
            }
        }
        previous = matrix[k][k].clone();
    }
    let value = matrix[size - 1][size - 1].clone();
    if negate { value.negate() } else { value }
}

/// The determinantal subresultant `S_j(f, g)` of univariate `f` (degree
/// `m`) and `g` (degree `n`), coefficients lowest first: rows
/// `x^(n-j-1) f, ..., f, x^(m-j-1) g, ..., g`, the first `m + n - 2j - 1`
/// columns plus the column of `x^i` for coefficient `i`.
fn subresultant(f: &[Integer], g: &[Integer], j: usize) -> Vec<Integer> {
    let (m, n) = (f.len() - 1, g.len() - 1);
    let width = m + n - j;
    let mut rows = Vec::new();
    for (source, count) in [(f, n - j), (g, m - j)] {
        for shift in (0..count).rev() {
            // Columns are powers width-1 down to 0.
            let mut row = vec![Integer::ZERO; width];
            for (power, coefficient) in source.iter().enumerate() {
                row[width - 1 - (power + shift)] = coefficient.clone();
            }
            rows.push(row);
        }
    }
    let size = rows.len();
    (0..=j)
        .map(|i| {
            let matrix = rows
                .iter()
                .map(|row| {
                    let mut square = row[..size - 1].to_vec();
                    square.push(row[width - 1 - i].clone());
                    square
                })
                .collect();
            determinant(matrix)
        })
        .collect()
}

fn sylvester_resultant(f: &[Integer], g: &[Integer]) -> Integer {
    if f.len() == 1 && g.len() == 1 {
        return Integer::ONE;
    }
    subresultant(f, g, 0).remove(0)
}

/// Random polynomials in `x, y, z` with x-degree exactly `degree`.
fn random(generator: &mut Generator, degree: u32) -> Polynomial {
    loop {
        let p = generator.sparse_polynomial(3, 5, 2);
        let lead = generator.sparse_polynomial(3, 2, 1);
        let x_power = sparse(3, &format!("x^{degree}"));
        let lead: Polynomial = Polynomial::new(
            3,
            MonomialOrder::Lexicographic,
            lead.terms()
                .iter()
                .filter(|(monomial, _)| monomial.exponents()[0] == 0)
                .cloned()
                .collect(),
        )
        .unwrap();
        if lead.is_zero() {
            continue;
        }
        let low: Polynomial = Polynomial::new(
            3,
            MonomialOrder::Lexicographic,
            p.terms()
                .iter()
                .filter(|(monomial, _)| monomial.exponents()[0] < degree)
                .cloned()
                .collect(),
        )
        .unwrap();
        return lead.multiply(&x_power, &run()).unwrap().add(&low).unwrap();
    }
}

const POINTS: [[i64; 3]; 3] = [[0, 2, -3], [0, -1, 5], [0, 7, 1]];

#[test]
fn pseudo_division_identity() {
    let _test = verin_test_support::start();
    pseudo_division_identity_cases(3);
}

#[test]
#[ignore = "slow: many random pseudo-divisions"]
fn pseudo_division_identity_sweep() {
    pseudo_division_identity_cases(MANY_CASES / 10);
}

fn pseudo_division_identity_cases(cases: usize) {
    let mut generator = Generator::new(11);
    for case in 0..cases {
        let (m, n) = (2 + case as u32 % 3, 1 + case as u32 % 2);
        let a = random(&mut generator, m);
        let b = random(&mut generator, n);
        let (q, r) = a.pseudo_divide(&b, 0, &run()).unwrap();
        assert_eq!(a.pseudo_remainder(&b, 0, &run()).unwrap(), r);
        let lead = Polynomial::new(
            3,
            MonomialOrder::Lexicographic,
            b.terms()
                .iter()
                .filter(|(monomial, _)| monomial.exponents()[0] == n)
                .map(|(monomial, c)| {
                    let mut exponents = monomial.exponents().to_vec();
                    exponents[0] = 0;
                    (verin_polynomials::Monomial::new(exponents), c.clone())
                })
                .collect(),
        )
        .unwrap();
        let mut scaled = a.clone();
        for _ in 0..(m - n + 1) {
            scaled = scaled.multiply(&lead, &run()).unwrap();
        }
        let back = q.multiply(&b, &run()).unwrap().add(&r).unwrap();
        assert_eq!(scaled, back);
        assert!(degree_in_x(&r).is_none_or(|d| d < n as usize));
    }
}

#[test]
fn pseudo_division_by_higher_degree_returns_dividend() {
    let _test = verin_test_support::start();
    let a = sparse(2, "x*y + 1");
    let b = sparse(2, "x^2 + y");
    let (q, r) = a.pseudo_divide(&b, 0, &run()).unwrap();
    assert!(q.is_zero());
    assert_eq!(r, a);
    let zero = Polynomial::zero(2, MonomialOrder::Lexicographic);
    assert!(a.pseudo_divide(&zero, 0, &run()).is_err());
}

#[test]
fn pseudo_remainder_in_another_variable() {
    let _test = verin_test_support::start();
    // In y: a = x*y^2 + 1, b = 2*y + x; prem = 4a - q*b = x^3 + 4.
    let a = sparse(2, "x*y^2 + 1");
    let b = sparse(2, "2*y + x");
    assert_eq!(
        a.pseudo_remainder(&b, 1, &run()).unwrap(),
        sparse(2, "x^3 + 4")
    );
}

/// Every element after the first two equals the determinantal
/// subresultant at sample points, and the resultant the Sylvester
/// determinant.
fn assert_against_sylvester(a: &Polynomial, b: &Polynomial, points: usize) {
    let sequence = a.subresultants(b, 0, &run()).unwrap();
    let resultant = a.resultant(b, 0, &run()).unwrap();
    let (m, n) = (degree_in_x(a).unwrap(), degree_in_x(b).unwrap());
    let (f, g, df, dg) = if m < n { (b, a, n, m) } else { (a, b, m, n) };
    assert_eq!(sequence[0], *f);
    assert_eq!(sequence[1], *g);
    for point in &POINTS[..points] {
        let point = *point;
        let fs = specialize(f, &point, df + 1);
        let gs = specialize(g, &point, dg + 1);
        for k in 2..sequence.len() {
            let j = degree_in_x(&sequence[k - 1]).unwrap() - 1;
            let expected = subresultant(&fs, &gs, j);
            assert_eq!(specialize(&sequence[k], &point, j + 1), expected);
        }
        let expected =
            sylvester_resultant(&specialize(a, &point, m + 1), &specialize(b, &point, n + 1));
        assert_eq!(specialize(&resultant, &point, 1)[0], expected);
    }
}

#[test]
fn subresultants_and_resultant_match_sylvester_determinants() {
    let _test = verin_test_support::start();
    sylvester_cases(2, 1);
}

#[test]
#[ignore = "slow: Sylvester determinants of many random pairs"]
fn subresultants_and_resultant_match_sylvester_determinants_sweep() {
    sylvester_cases(MANY_CASES / 10, POINTS.len());
}

fn sylvester_cases(cases: usize, points: usize) {
    let mut generator = Generator::new(5);
    for case in 0..cases {
        let m = 1 + case as u32 % 4;
        let n = 1 + (case as u32 / 2) % 3;
        let a = random(&mut generator, m);
        let b = random(&mut generator, n);
        assert_against_sylvester(&a, &b, points);
    }
}

#[test]
fn defective_sequences_match_sylvester_determinants() {
    let _test = verin_test_support::start();
    // A degree gap of two: x^4 + y and x^3 + y leave the remainder
    // y - x*y of degree 1, below deg b - 1 (an abnormal step).
    let a = sparse(2, "x^4 + y");
    let b = sparse(2, "x^3 + y");
    let sequence = a.subresultants(&b, 0, &run()).unwrap();
    assert_eq!(degree_in_x(&sequence[2]), Some(1));
    assert_against_sylvester(&a, &b, 1);
}

#[test]
#[ignore = "slow: Sylvester determinants of order 14"]
fn knuth_example_matches_sylvester_determinants() {
    let a = sparse(3, "x^6 + y*x^4 + x^3 + z*x + 1");
    let b = sparse(3, "x^5 + y*x^2 + z");
    assert_against_sylvester(&a, &b, POINTS.len());
    let a = sparse(3, "x^8 + x^6 - 3*x^4 - 3*x^3 + 8*x^2 + 2*x - 5");
    let b = sparse(3, "3*x^6 + 5*x^4 - 4*x^2 - 9*x + 21");
    assert_against_sylvester(&a, &b, POINTS.len());
    assert_against_sylvester(&b, &a, POINTS.len());
}

#[test]
fn resultant_vanishes_exactly_with_a_common_factor() {
    let _test = verin_test_support::start();
    common_factor_cases(2);
}

#[test]
#[ignore = "slow: many random resultants and gcds"]
fn resultant_vanishes_exactly_with_a_common_factor_sweep() {
    common_factor_cases(MANY_CASES / 10);
}

fn common_factor_cases(cases: usize) {
    let mut generator = Generator::new(23);
    for case in 0..cases {
        let h = random(&mut generator, 1 + case as u32 % 2);
        let u = random(&mut generator, 1);
        let v = random(&mut generator, 1 + case as u32 % 3);
        let a = product(&[&h, &u]);
        let b = product(&[&h, &v]);
        assert!(a.resultant(&b, 0, &run()).unwrap().is_zero());
        let resultant = u.resultant(&v, 0, &run()).unwrap();
        let (gcd, _, _) = u.gcd(&v, &run()).unwrap();
        let common = degree_in_x(&gcd).unwrap_or(0) > 0;
        assert_eq!(resultant.is_zero(), common);
    }
}

#[test]
fn resultant_edge_cases() {
    let _test = verin_test_support::start();
    let zero = Polynomial::zero(2, MonomialOrder::Lexicographic);
    let a = sparse(2, "x^2*y + 1");
    assert!(a.resultant(&zero, 0, &run()).unwrap().is_zero());
    // A constant in x: res(a, c) = c^deg a, res(c, a) too (sign +).
    let c = sparse(2, "y + 2");
    let expected = product(&[&c, &c]);
    assert_eq!(a.resultant(&c, 0, &run()).unwrap(), expected);
    assert_eq!(c.resultant(&a, 0, &run()).unwrap(), expected);
    // Swapping odd degrees negates.
    let b = sparse(2, "x - y");
    let left = a.resultant(&b, 0, &run()).unwrap();
    let right = b.resultant(&a, 0, &run()).unwrap();
    assert_eq!(left, right);
    let cubic = sparse(2, "x^3 + y");
    let left = cubic.resultant(&b, 0, &run()).unwrap();
    assert_eq!(b.resultant(&cubic, 0, &run()).unwrap(), left.negate());
    assert_eq!(left, sparse(2, "-y^3 - y"));
}

#[test]
fn dense_resultant_of_linear_powers_preserves_sign() {
    let _test = verin_test_support::start();
    // The resultant of (x-c)^m and B(x) is B(c)^m. These answers span
    // several word primes. Both degrees are odd, so order matters.
    let root = sparse(2, "x - 2");
    let a = product(&[&root; 33]);
    let b = sparse(2, "-5*x^5 + 2*x^4 + x^3 - x^2 + x + 1");
    let value = sparse(2, "-121");
    let expected = product(&[&value; 33]);
    assert_eq!(a.resultant(&b, 0, &run()).unwrap(), expected);
    assert_eq!(b.resultant(&a, 0, &run()).unwrap(), expected.negate());
}

#[test]
fn dense_resultant_keeps_the_fibre_where_the_degree_drops() {
    let _test = verin_test_support::start();
    let root = sparse(2, "x - 2");
    // The second input drops degree at y=0; the resultant still has
    // that fibre (with the formal degree), not a hole at that point.
    let factor = sparse(2, "x*y - 1");
    let other = sparse(2, "x - 1");
    let b = product(&[&factor, &other, &other, &other, &other]);
    let a = product(&[&root; 9]);
    let value = sparse(2, "2*y - 1");
    let expected = product(&[&value; 9]);
    assert_eq!(a.resultant(&b, 0, &run()).unwrap(), expected);
    assert_eq!(b.resultant(&a, 0, &run()).unwrap(), expected.negate());
}

#[test]
fn subresultant_edge_cases() {
    let _test = verin_test_support::start();
    let zero = Polynomial::zero(2, MonomialOrder::Lexicographic);
    let a = sparse(2, "x^2*y + 1");
    assert!(zero.subresultants(&zero, 0, &run()).unwrap().is_empty());
    assert_eq!(a.subresultants(&zero, 0, &run()).unwrap(), vec![a.clone()]);
    assert_eq!(zero.subresultants(&a, 0, &run()).unwrap(), vec![a.clone()]);
    let b = sparse(2, "x^3 + y");
    assert_eq!(a.subresultants(&b, 0, &run()).unwrap()[0], b);
}

#[test]
fn discriminants() {
    let _test = verin_test_support::start();
    let quadratic = sparse(3, "x^2 + y*x + z");
    assert_eq!(
        quadratic.discriminant(0, &run()).unwrap().unwrap(),
        sparse(3, "y^2 - 4*z")
    );
    let cubic = sparse(3, "x^3 + y*x + z");
    assert_eq!(
        cubic.discriminant(0, &run()).unwrap().unwrap(),
        sparse(3, "-4*y^3 - 27*z^2")
    );
    let non_monic = sparse(3, "y*x^2 + x + z");
    assert_eq!(
        non_monic.discriminant(0, &run()).unwrap().unwrap(),
        sparse(3, "1 - 4*y*z")
    );
    let linear = sparse(3, "y*x + z");
    assert_eq!(
        linear.discriminant(0, &run()).unwrap().unwrap(),
        sparse(3, "1")
    );
    assert!(
        sparse(3, "y + 1")
            .discriminant(0, &run())
            .unwrap()
            .is_none()
    );
    let square = product(&[&linear, &linear, &sparse(3, "x + 1")]);
    assert!(square.discriminant(0, &run()).unwrap().unwrap().is_zero());
}

#[test]
fn interrupted_runs_stop() {
    let _test = verin_test_support::start();
    let a = sparse(2, "x^4 + y*x + 1");
    let b = sparse(2, "x^3 + y");
    assert!(a.subresultants(&b, 0, &expired_run()).is_err());
    assert!(a.pseudo_remainder(&b, 0, &expired_run()).is_err());
}

/// With `a = Π (x - r_i)` the resultant is `Π b(r_i)`. The leading
/// coefficient `y - 2` of `b` vanishes at an interpolation node.
#[test]
#[ignore = "slow: resultants with many terms and two parameters"]
fn dense_resultant_with_two_parameters() {
    let run = run();
    let roots = [sparse(3, "y"), sparse(3, "z"), sparse(3, "y + z + 1")];
    let coefficients = ["y - 2", "z + 1", "y*z - 1", "y^2 + z - 3"];
    let x = sparse(3, "x");
    let evaluate = |point: &Polynomial| {
        let mut value = Polynomial::zero(3, MonomialOrder::Lexicographic);
        for coefficient in coefficients {
            value = value
                .multiply(point, &run)
                .unwrap()
                .add(&sparse(3, coefficient))
                .unwrap();
        }
        value
    };
    let b = evaluate(&x);
    let mut a = sparse(3, "1");
    let mut expected = sparse(3, "1");
    for root in &roots {
        a = a.multiply(&x.subtract(root).unwrap(), &run).unwrap();
        expected = expected.multiply(&evaluate(root), &run).unwrap();
    }
    assert_eq!(a.resultant(&b, 0, &run).unwrap(), expected);
    // Both degrees are odd.
    assert_eq!(b.resultant(&a, 0, &run).unwrap(), expected.negate());
    // A common factor makes it vanish identically.
    let factor = sparse(3, "x*y + z - 1");
    let left = a.multiply(&factor, &run).unwrap();
    let right = b.multiply(&factor, &run).unwrap();
    assert!(left.resultant(&right, 0, &run).unwrap().is_zero());
}

/// The same with coefficients linear in each parameter, just dense enough
/// for evaluation: the resultant is `b(y) b(z) b(1)`.
#[test]
fn small_dense_resultant_with_two_parameters() {
    let _test = verin_test_support::start();
    let run = run();
    let a = sparse(3, "x^3 - x^2*y - x^2*z - x^2 + x*y*z + x*y + x*z - y*z");
    let b = sparse(3, "x^3 + x^2*y + x^2 + x*z - x + y + z + 2");
    let values = [
        sparse(3, "2*y^3 + y^2 + y*z + z + 2"),
        sparse(3, "z^3 + y*z^2 + 2*z^2 + y + 2"),
        sparse(3, "2*y + 2*z + 3"),
    ];
    let expected = product(&[&values[0], &values[1], &values[2]]);
    assert_eq!(a.resultant(&b, 0, &run).unwrap(), expected);
}

#[test]
#[ignore = "slow: Sylvester determinants of dense pairs with two parameters"]
fn dense_pairs_with_two_parameters_match_sylvester_determinants() {
    let mut generator = Generator::new(8803);
    for _ in 0..30 {
        let a = generator.sparse_polynomial(3, 40, 4);
        let b = generator.sparse_polynomial(3, 40, 3);
        if degree_in_x(&a) > Some(0) && degree_in_x(&b) > Some(0) {
            assert_against_sylvester(&a, &b, POINTS.len());
        }
    }
}

#[test]
fn huge_degrees_decline_without_a_dense_list() {
    let _test = verin_test_support::start();
    let high = sparse(2, "x^4294967295 + y");
    let low = sparse(2, "x + 1");
    let declined = PolynomialError::Undecided;
    assert_eq!(high.resultant(&low, 0, &run()), Err(declined.clone()));
    assert_eq!(high.discriminant(0, &run()), Err(declined.clone()));
    assert_eq!(high.pseudo_divide(&low, 0, &run()), Err(declined));
}
