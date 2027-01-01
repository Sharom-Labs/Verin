use crate::support::*;

#[test]
fn powers_of_sums_multiply_out() {
    assert_eq!(after("(x+1)**3", expand), "x³ + 3·x² + 3·x + 1");
    assert_eq!(
        after("(x+y+1)**2", expand),
        "2·x·y + x² + y² + 2·x + 2·y + 1"
    );
}

#[test]
fn products_distribute() {
    assert_eq!(after("(x+1)*(x-1)", expand), "x² - 1");
    assert_eq!(after("2*(x+y)", expand), "2·x + 2·y");
}

#[test]
fn products_of_short_sums_collect_shared_symbols() {
    with_ctx(|ctx| {
        assert_eq!(
            expand(ctx, parse(ctx, "(x+y+2)*(x+z-3)"))?,
            parse(ctx, "x^2+x*y+x*z+y*z-x-3*y+2*z-6"),
        );
        Ok(())
    });
}

#[test]
fn definedness_lost_while_multiplying_out_becomes_a_guard() {
    assert_eq!(after("x*(1/x + 1)", expand), "x + 1  (x ≠ 0)");
}

#[test]
fn input_guards_are_kept() {
    with_ctx(|ctx| {
        let e = parse(ctx, "(x/x)*(y+1)**2");
        assert_eq!(text(ctx, expand(ctx, e)?), "y² + 2·y + 1  (x ≠ 0)");
        let expanded = parse(ctx, "(x/x)*(y^2 + 2*y + 1)");
        assert_eq!(expand(ctx, expanded)?, expanded);
        Ok(())
    });
}

#[test]
fn function_arguments_expand_inside() {
    assert_eq!(after("sin(x*(x+1))", expand), "sin(x² + x)");
    assert_eq!(after("(sin(x)+1)**2", expand), "2·sin(x) + sin(x)² + 1");
}

#[test]
fn the_work_does_not_follow_the_size_of_an_exponent() {
    with_ctx(|ctx| {
        assert_eq!(
            expand(ctx, parse(ctx, "(x + y)*x**4000000000"))?,
            parse(ctx, "x**4000000001 + y*x**4000000000"),
        );
        Ok(())
    });
}

#[test]
fn negative_powers_keep_an_expanded_denominator() {
    assert_eq!(after("(x+1)**-2", expand), "1/(x² + 2·x + 1)");
    assert_eq!(
        after("(x+1)**2/(y+1)", expand),
        "x²/(y + 1) + 2·x/(y + 1) + 1/(y + 1)"
    );
}

#[test]
fn rational_powers_combine_through_construction() {
    assert_eq!(after("(x**(1/2)+1)**2", expand), "x + 2·√x + 1");
}

#[test]
fn numbers_and_symbols_are_already_expanded() {
    assert_eq!(after("7", expand), "7");
    assert_eq!(after("x", expand), "x");
}

#[test]
fn expand_collects_coefficients_beyond_the_construction_budget() {
    use verin_kernel::Integer;

    with_ctx(|ctx| {
        let x = parse(ctx, "x");
        let large = Integer::ONE.shift_left(10_001);
        let p = ctx.multiply(ctx.integer(large.clone())?, x)?;
        let q = ctx.multiply(ctx.integer(Integer::ONE.subtract(&large))?, x)?;
        assert_eq!(expand(ctx, ctx.add(p, q)?)?, x);
        Ok(())
    });
}

#[test]
fn an_expanded_integer_polynomial_has_the_same_canonical_form_as_its_written_terms() {
    with_ctx(|ctx| {
        // Mixed plain symbols, powers, unit coefficients, and negative
        // coefficients give distinct structural orders within the sum.
        let factored = parse(ctx, "(x+y-1)^5");
        let written = parse(
            ctx,
            "x^5+5*x^4*y+10*x^3*y^2+10*x^2*y^3+5*x*y^4+y^5 \
            -5*x^4-20*x^3*y-30*x^2*y^2-20*x*y^3-5*y^4 \
            +10*x^3+30*x^2*y+30*x*y^2+10*y^3-10*x^2-20*x*y-10*y^2+5*x+5*y-1",
        );
        assert_eq!(expand(ctx, factored)?, written);
        assert_eq!(expand(ctx, written)?, written);
        Ok(())
    });
}

#[test]
#[ignore = "slow: builds both a wide expanded integer sum and its written terms"]
fn a_wide_expansion_agrees_with_the_written_sum_of_signed_terms() {
    let wide_positive = "1361129467683753853853498429727072845831";
    let wide_negative = "-1361129467683753853853498429727072845832";
    for (third, positive, negative) in [
        ("1", "2", "-1"),
        ("a*b^2*c*d^3*e", "2", "-1"),
        ("1", wide_positive, wide_negative),
        ("a*b^2*c*d^3*e", wide_positive, wide_negative),
    ] {
        with_ctx(|ctx| {
            let powers = (1..=512).map(|i| format!("y^{i}")).collect::<Vec<_>>();
            let prefix = format!("{positive}*x^2 + ({negative})*x + {third}");
            let source = format!("({prefix})*(1+{})", powers.join("+"));
            let mut written = prefix;
            for power in powers {
                written.push_str(&format!(
                    " + {positive}*x^2*{power} + ({negative})*x*{power} + {third}*{power}"
                ));
            }
            assert_eq!(expand(ctx, parse(ctx, &source))?, parse(ctx, &written));
            Ok(())
        });
    }
}

#[test]
#[ignore = "slow: compares an expansion with over thirty thousand explicit products"]
fn a_wide_grid_expansion_agrees_with_individually_constructed_terms() {
    with_ctx(|ctx| {
        use verin_kernel::{BuiltinFunction, Integer};

        // Different coefficients on two axes exercise both weighted and
        // unweighted monomials, as well as constants, symbols, and powers.
        let [x, y] = [parse(ctx, "x"), parse(ctx, "y")];
        let axis = |symbol, stride| {
            (0..=182)
                .map(|n| {
                    let power = ctx.power(symbol, ctx.integer(Integer::from_i64(n))?)?;
                    if n % stride == 0 && n != 0 {
                        ctx.multiply(ctx.integer(Integer::from_i64(-3))?, power)
                    } else {
                        Ok(power)
                    }
                })
                .collect::<Result<Vec<_>, _>>()
        };
        let xs = axis(x, 3)?;
        let ys = axis(y, 5)?;
        let xsum = ctx.construct_builtin(BuiltinFunction::Add, &xs)?;
        let ysum = ctx.construct_builtin(BuiltinFunction::Add, &ys)?;
        // Do the large expansion first: it must work with a cold intern table.
        let expanded = expand(ctx, ctx.multiply(xsum, ysum)?)?;
        let mut terms = Vec::with_capacity(xs.len() * ys.len());
        for a in xs {
            for &b in &ys {
                terms.push(ctx.multiply(a, b)?);
            }
        }
        assert_eq!(
            expanded,
            ctx.construct_builtin(BuiltinFunction::Add, &terms)?
        );
        Ok(())
    });
}

#[test]
fn a_power_of_a_base_that_expands_to_a_constant_has_no_monomial_degree_limit() {
    for (input, expected) in [
        ("((x+1)*(x-1)-x^2+2)^4294967296", "1"),
        ("((x+1)*(x-1)-x^2)^4294967297", "-1"),
    ] {
        with_ctx(|ctx| {
            let value = expand(ctx, parse(ctx, input))?;
            assert_eq!(value, parse(ctx, expected));
            Ok(())
        });
    }
}

#[test]
fn expansion_preserves_a_pole_when_its_generator_cancels() {
    use verin_kernel::ErrorKind;
    with_checked_ctx(|ctx| {
        let input = parse(ctx, "(x+1)/y - x/y - 1/y");
        let output = expand(ctx, input)?;
        let y = parse(ctx, "y");
        let zero = parse(ctx, "0");
        let at = |value, point| verin_rewriting::substitute(ctx, value, &[(y, point)]);
        assert!(matches!(
            at(input, zero).unwrap_err().kind,
            ErrorKind::Undefined { .. }
        ));
        assert!(matches!(
            at(output, zero).unwrap_err().kind,
            ErrorKind::Undefined { .. }
        ));
        assert_eq!(at(output, parse(ctx, "2"))?, zero);
        Ok(())
    });
}
