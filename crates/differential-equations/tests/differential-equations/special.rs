use verin_differential_equations::field::Field;
use verin_differential_equations::special::{
    NamedForm, bessel_form, gauss_form, normal_form_of, solve, whittaker_form,
};

use crate::support::{answer, with_ctx, with_rational_functions};

#[test]
fn airys_equation_is_recognized() {
    with_rational_functions(|f, read| {
        assert_eq!(
            solve(f, &read("x"))?,
            Some(NamedForm::Airy {
                argument: read("x")
            })
        );
        Ok(())
    });
}

#[test]
#[ignore = "slow: three forms"]
fn named_equations_are_recognized() {
    with_rational_functions(|f, read| {
        let k = f.constants;
        let third = k.ratio(1, 9)?;
        // Bessel's equation of order 1/3 in the normal form
        assert_eq!(
            solve(f, &read("-1 - 5/(36*x^2)"))?,
            Some(NamedForm::Bessel {
                argument_squared: read("-x^2"),
                order_squared: third,
            })
        );
        // Legendre's equation of degree 1/3: 4/9 = ν (ν + 1)
        let legendre = solve(f, &read("-1/(1 - x^2)^2 - 4/(9*(1 - x^2))"))?;
        assert!(matches!(legendre, Some(NamedForm::Gauss { .. })));
        // Two conjugate points and infinity
        let pair = solve(f, &read("2/(x^2 + 1)^2 + 3/(x^2 + 1)"))?;
        assert!(matches!(pair, Some(NamedForm::Gauss { .. })));
        Ok(())
    });
}

/// The constant in the argument is found, not only its poles.
#[test]
#[ignore = "slow: many changes of the variable"]
fn a_change_of_the_variable_is_undone() {
    with_rational_functions(|f, read| {
        let k = f.constants;
        let order = k.ratio(3, 5)?;
        for argument in ["x^3 + 2*x + 7", "5*x - 2", "1/x + x^3 - 4"] {
            let h = read(argument);
            let r = bessel_form(f, &h, &order)?.unwrap();
            assert_eq!(
                solve(f, &r)?,
                Some(NamedForm::Bessel {
                    argument_squared: h,
                    order_squared: order.clone(),
                }),
                "{argument}"
            );
        }
        let (first, last) = (k.ratio(1, 3)?, k.ratio(2, 7)?);
        for (scale, argument) in [
            (1, "x^2 + 3*x + 5"),
            (2, "x + 1"),
            (1, "1/(x - 1) + 2*x + 3"),
        ] {
            let scale = k.integer(scale)?;
            let eta = read(argument);
            let r = whittaker_form(f, &scale, &eta, &first, &last)?.unwrap();
            let found = solve(f, &r)?.unwrap();
            assert_eq!(normal_form_of(f, &found)?, Some(r), "{argument}");
            let NamedForm::Whittaker { order_squared, .. } = found else {
                panic!("{argument}");
            };
            assert_eq!(order_squared, last);
        }
        let (a, b, c) = (k.ratio(1, 9)?, k.ratio(1, 25)?, k.ratio(1, 49)?);
        let r = gauss_form(f, &read("x/(x + 2)"), &a, &b, &c)?.unwrap();
        assert!(matches!(solve(f, &r)?, Some(NamedForm::Gauss { .. })));
        Ok(())
    });
}

#[test]
#[ignore = "slow: many changes of the variable"]
fn solutions_are_written_in_named_functions() {
    for (left, is_named) in [
        ("q - x*y", true),
        ("x^2*q + x*p + (x^2 - 1/9)*y", true),
        ("q - (x^3 + 1)*y", false),
    ] {
        with_ctx(|ctx| {
            let found = answer(ctx, left);
            assert!(!found.has_general(), "{left}");
            assert_eq!(!found.special.is_empty(), is_named, "{left}");
            for family in &found.special {
                assert!(family.is_basis, "{left}");
            }
            Ok(())
        });
    }
}
