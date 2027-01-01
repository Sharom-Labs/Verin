use verin_kernel::*;

use crate::support::*;

#[test]
fn readable_python_with_division() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let one = integer(ctx, 1);
        let x_plus_one = add(ctx, &[x, one]);
        let e = divide(ctx, power(ctx, sin(ctx, x), integer(ctx, 2)), x_plus_one);
        assert_eq!(code(ctx, e), "sin(x)**2/(x + 1)");
        assert_eq!(code(ctx, add(ctx, &[x, negate(ctx, y)])), "x - y");
        assert_eq!(
            code(ctx, negate(ctx, power(ctx, x, integer(ctx, 2)))),
            "-x**2"
        );
        let two_y = multiply(ctx, &[integer(ctx, 2), y]);
        assert_eq!(
            code(ctx, divide(ctx, one, multiply(ctx, &[two_y, x]))),
            "1/(2*x*y)"
        );
        assert_eq!(code(ctx, power(ctx, integer(ctx, 2), x)), "2**x");
        assert_eq!(code(ctx, power(ctx, integer(ctx, -2), x)), "(-2)**x");
        assert_eq!(code(ctx, power(ctx, x, negate(ctx, y))), "x**(-y)");
        assert_eq!(code(ctx, power(ctx, negate(ctx, x), y)), "(-x)**y");
        Ok(())
    });
}

#[test]
fn rational_only_where_python_would_see_a_float() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let half = fraction(ctx, 1, 2);
        assert_eq!(code(ctx, half), "Rational(1, 2)");
        assert_eq!(code(ctx, fraction(ctx, -1, 2)), "Rational(-1, 2)");
        assert_eq!(code(ctx, multiply(ctx, &[half, x])), "x/2");
        let three_quarters = fraction(ctx, 3, 4);
        let e = multiply(ctx, &[three_quarters, sqrt(ctx, x)]);
        assert_eq!(code(ctx, e), "3*x**Rational(1, 2)/4");
        assert_eq!(code(ctx, add(ctx, &[x, half])), "x + Rational(1, 2)");
        assert_eq!(
            code(ctx, add(ctx, &[x, fraction(ctx, -1, 2)])),
            "x - Rational(1, 2)"
        );
        assert_eq!(
            code(ctx, power(ctx, x, fraction(ctx, -1, 2))),
            "1/x**Rational(1, 2)"
        );
        Ok(())
    });
}

#[test]
fn numbers_alone_are_wrapped_so_python_never_computes_them() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        assert_eq!(code(ctx, integer(ctx, 5)), "Integer(5)");
        assert_eq!(code(ctx, integer(ctx, -5)), "Integer(-5)");
        assert_eq!(code(ctx, add(ctx, &[x, integer(ctx, 1)])), "x + 1");
        // A rational exponent is already an expression.
        let root = multiply(ctx, &[pi(ctx), sqrt(ctx, integer(ctx, 2))]);
        assert_eq!(code(ctx, root), "pi*2**Rational(1, 2)");
        let big = power(ctx, integer(ctx, 2), integer(ctx, 100));
        assert_eq!(
            code(ctx, multiply(ctx, &[big, x])),
            "1267650600228229401496703205376*x"
        );
        Ok(())
    });
}

#[test]
fn guards_are_assume_calls() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        assert_eq!(
            code(ctx, divide(ctx, x, x)),
            "Integer(1).assume(x.not_equal_to(0))"
        );
        let zero = integer(ctx, 0);
        let conditions = [not_equal(ctx, y, zero), not_equal(ctx, x, zero)];
        let e = ctx.guarded(add(ctx, &[x, y]), &conditions)?;
        assert_eq!(
            code(ctx, e),
            "(x + y).assume(x.not_equal_to(0)).assume(y.not_equal_to(0))"
        );
        let minus_five = ctx.guarded(integer(ctx, -5), &conditions[..1])?;
        assert_eq!(
            code(ctx, minus_five),
            "Integer(-5).assume(y.not_equal_to(0))"
        );
        let half = ctx.guarded(fraction(ctx, 1, 2), &conditions[..1])?;
        assert_eq!(code(ctx, half), "Rational(1, 2).assume(y.not_equal_to(0))");
        Ok(())
    });
}

#[test]
fn conditions_are_methods_and_operators() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let one = integer(ctx, 1);
        let less = call(ctx, BuiltinFunction::Less, &[x, one]);
        let equal = call(ctx, BuiltinFunction::Equal, &[add(ctx, &[x, one]), y]);
        assert_eq!(code(ctx, equal), "(x + 1).equal_to(y)");
        let one_equal = call(ctx, BuiltinFunction::Equal, &[one, x]);
        assert_eq!(code(ctx, one_equal), "Integer(1).equal_to(x)");
        let both = call(ctx, BuiltinFunction::And, &[less, equal]);
        assert_eq!(code(ctx, both), "x.less_than(1) & (x + 1).equal_to(y)");
        let not = call(ctx, BuiltinFunction::Not, &[both]);
        assert_eq!(code(ctx, not), "~(x.less_than(1) & (x + 1).equal_to(y))");
        let either = call(ctx, BuiltinFunction::Or, &[both, less]);
        assert_eq!(
            code(ctx, either),
            "x.less_than(1) & (x + 1).equal_to(y) | x.less_than(1)"
        );
        let implies = call(ctx, BuiltinFunction::Implies, &[both, less]);
        assert_eq!(
            code(ctx, implies),
            "(x.less_than(1) & (x + 1).equal_to(y)).implies(x.less_than(1))"
        );
        assert_eq!(
            code(ctx, call(ctx, BuiltinFunction::False, &[])),
            "Condition.false"
        );
        Ok(())
    });
}

#[test]
fn names_holds_and_decorations() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        assert_eq!(code(ctx, symbol(ctx, "alpha_1")), "alpha_1");
        assert_eq!(code(ctx, symbol(ctx, "lambda")), "Symbol(\"lambda\")");
        assert_eq!(code(ctx, symbol(ctx, "x y")), "Symbol(\"x y\")");
        assert_eq!(
            code(ctx, decorated(ctx, "x", hat())),
            "Symbol(\"x\", decorations=Decorations(over=\"hat\"))"
        );
        let stacked = Decorations {
            under: vec![Mark::Line, Mark::Line],
            left_superscript: Some("14".into()),
            primes: 1,
            ..Decorations::default()
        };
        assert_eq!(
            code(ctx, decorated(ctx, "A", stacked)),
            "Symbol(\"A\", decorations=Decorations(under=(\"line\", \"line\"), left_superscript=\"14\", primes=1))"
        );
        let g = named(ctx, "g", &[x]);
        assert_eq!(
            code(ctx, g),
            "Function(\"g\", decorations=Decorations(over=\"hat\"))(x)"
        );
        let held = call(ctx, BuiltinFunction::Hold, &[x]);
        assert_eq!(code(ctx, add(ctx, &[held, x])), "x + hold(x)");
        assert_eq!(code(ctx, pi(ctx)), "pi");
        assert_eq!(
            code(ctx, call(ctx, BuiltinFunction::Tuple, &[x])),
            "Tuple(x)"
        );
        Ok(())
    });
}

#[test]
fn integers_past_the_decimal_length_limit_are_hexadecimal() {
    with_ctx(|ctx| {
        // 2^13440 has 4,046 digits; Python reads 4,300 at most by default.
        let mut limbs = vec![0; 210];
        limbs.push(1);
        let digits = format!("0x1{}", "0".repeat(210 * 16));
        let big = ctx.integer(Integer::from_sign_and_limbs(false, limbs.clone()))?;
        assert_eq!(code(ctx, big), format!("Integer({digits})"));
        let negative = ctx.integer(Integer::from_sign_and_limbs(true, limbs))?;
        assert_eq!(code(ctx, negative), format!("Integer(-{digits})"));
        let x = symbol(ctx, "x");
        assert_eq!(
            code(ctx, add(ctx, &[x, negative])),
            format!("x - {digits}")
        );
        Ok(())
    });
}

#[test]
fn a_power_too_large_to_write_out_is_never_computed_by_python() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let (two, huge) = (integer(ctx, 2), integer(ctx, 10_000_000_000));
        let reciprocal = power(ctx, two, negate(ctx, huge));
        assert_eq!(
            code(ctx, multiply(ctx, &[x, reciprocal])),
            "x/Integer(2)**10000000000"
        );
        let tuple = call(ctx, BuiltinFunction::Tuple, &[x, power(ctx, two, huge)]);
        assert_eq!(code(ctx, tuple), "Tuple(x, Integer(2)**10000000000)");
        Ok(())
    });
}

#[test]
fn symbols_never_take_the_name_of_a_printed_helper() {
    with_ctx(|ctx| {
        for name in ["special", "units", "bytes", "Piecewise", "__import__"] {
            assert_eq!(
                code(ctx, symbol(ctx, name)),
                format!("Symbol(\"{name}\")")
            );
        }
        Ok(())
    });
}
