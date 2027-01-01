use verin_differential_equations::field::{ConstantField, Field};
use verin_differential_equations::formal::{Place, formal_parts};

use crate::support::{operator, with_rational_functions};

/// The degree, ramification, order of the pole in `σ`, and multiplicity of
/// each part.
type Shape = (usize, u32, usize, usize);

#[test]
fn a_double_exponent_is_counted_twice() {
    assert_shapes(&[(&["1/(4*x^2)", "0", "1"], false, &[(1, 1, 0, 2)])]);
}

#[test]
#[ignore = "slow: eight equations"]
fn formal_solutions_are_counted_with_their_conjugates() {
    assert_shapes(&[
        // Airy at infinity: exp(±(2/3) x^(3/2))
        (&["-x", "0", "1"], true, &[(2, 2, 3, 1)]),
        // exp(±√2 x), exp(±x)
        (&["-2", "0", "1"], true, &[(2, 1, 1, 1)]),
        (&["-1", "0", "1"], true, &[(1, 1, 1, 1), (1, 1, 1, 1)]),
        // y⁗ = x y
        (&["-x", "0", "0", "0", "1"], true, &[(4, 4, 5, 1)]),
        // Euler: x² and x³, a double exponent, and (1 ± √5)/2
        (
            &["6/x^2", "-4/x", "1"],
            false,
            &[(1, 1, 0, 1), (1, 1, 0, 1)],
        ),
        (&["1/(4*x^2)", "0", "1"], false, &[(1, 1, 0, 2)]),
        (&["-1/x^2", "0", "1"], false, &[(2, 1, 0, 1)]),
        // x³ y' + 2 y = 0 after D: exp(1/x²) and a regular part
        (&["0", "2/x^3", "1"], false, &[(1, 1, 0, 1), (1, 1, 2, 1)]),
    ]);
}

/// The coefficients, whether the point is infinity, and the parts.
type Case<'a> = (&'a [&'a str], bool, &'a [Shape]);

fn assert_shapes(cases: &[Case<'_>]) {
    with_rational_functions(|f, read| {
        for &(coefficients, at_infinity, expected) in cases {
            let equation = operator(f, read, coefficients);
            let place = if at_infinity {
                Place::Infinity
            } else {
                Place::Finite(f.constants.zero())
            };
            let parts = formal_parts(f, &equation, &place)?.unwrap();
            let mut shapes: Vec<Shape> = parts
                .iter()
                .map(|part| {
                    let (pole, ramification) = part.slope();
                    (part.degree(), ramification, pole, part.multiplicity)
                })
                .collect();
            shapes.sort_unstable();
            assert_eq!(shapes, expected, "{coefficients:?}");
        }
        Ok(())
    });
}

/// `Ai(x) ~ x^(-1/4) exp(-(2/3) x^(3/2))`: with `τ = 1/x = σ²` the part is
/// `E = σ⁻³ + 1/4`.
#[test]
fn the_exponent_of_airys_equation_is_a_quarter() {
    with_rational_functions(|f, read| {
        let airy = operator(f, read, &["-x", "0", "1"]);
        let parts = formal_parts(f, &airy, &Place::Infinity)?.unwrap();
        let k = f.constants;
        let part = &parts[0];
        assert_eq!(part.irregular.len(), 3);
        assert!(part.irregular[0].is_zero() && part.irregular[1].is_zero());
        // λ - 1/4
        let constant = part.exponent.coefficients()[0].coefficient(k, 0);
        assert_eq!(constant, k.ratio(-1, 4)?);
        assert!(k.rational_value(&constant).is_some());
        Ok(())
    });
}
