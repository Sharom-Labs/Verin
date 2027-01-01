use verin_differential_equations::series::{residual_order, series_solutions};

use crate::support::{operator, with_rational_functions};

#[test]
fn series_solve_to_their_order() {
    with_rational_functions(|f, read| {
        // (coefficients, number of solutions, whether a logarithm occurs)
        let cases: [(&[&str], usize, bool); 6] = [
            // Ordinary point: Airy.
            (&["-x", "0", "1"], 2, false),
            // Bessel of orders 0, 1, and 1/2.
            (&["x^2", "x", "x^2"], 2, true),
            (&["x^2 - 1", "x", "x^2"], 2, true),
            (&["x^2 - 1/4", "x", "x^2"], 2, false),
            // Exponents 0 and 1 apart by an integer.
            (&["1", "0", "x"], 2, true),
            // Legendre at 0.
            (&["6", "-2*x", "1 - x^2"], 2, false),
        ];
        const COUNT: usize = 8;
        for (coefficients, count, logarithm) in cases {
            let equation = operator(f, read, coefficients);
            let found = series_solutions(f, &equation, COUNT)?;
            assert!(found.regular && !found.outside_field);
            assert_eq!(found.solutions.len(), count, "{coefficients:?}");
            let mut has_logarithm = false;
            for series in &found.solutions {
                assert_eq!(series.terms.len(), COUNT);
                has_logarithm |= series.terms.iter().any(|p| p.degree_or_zero() > 0);
                let order = residual_order(f, &equation, series)?;
                assert!(order.is_none_or(|order| order >= COUNT), "{coefficients:?}");
            }
            assert_eq!(has_logarithm, logarithm, "{coefficients:?}");
        }
        Ok(())
    });
}

#[test]
fn an_irregular_point_is_reported() {
    with_rational_functions(|f, read| {
        // x³ y'' + y = 0
        let equation = operator(f, read, &["1", "0", "x^3"]);
        assert!(!series_solutions(f, &equation, 4)?.regular);
        Ok(())
    });
}
