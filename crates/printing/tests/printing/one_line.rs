use verin_kernel::*;

use crate::support::*;

#[test]
fn the_design_example() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let square = power(ctx, x, integer(ctx, 2));
        let term = multiply(ctx, &[pi(ctx), sqrt(ctx, integer(ctx, 2))]);
        let e = add(ctx, &[fraction(ctx, 1, 2), term, square]);
        assert_eq!(line(ctx, e), "x² + π·√2 + 1/2");
        Ok(())
    });
}

#[test]
fn subtraction_and_division_come_from_signs_and_exponents() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let two = integer(ctx, 2);
        assert_eq!(line(ctx, add(ctx, &[x, negate(ctx, y)])), "x - y");
        assert_eq!(line(ctx, divide(ctx, x, y)), "x/y");
        assert_eq!(line(ctx, power(ctx, x, integer(ctx, -1))), "1/x");
        assert_eq!(line(ctx, power(ctx, x, integer(ctx, -2))), "1/x²");
        assert_eq!(line(ctx, negate(ctx, x)), "-x");
        let two_y = multiply(ctx, &[two, y]);
        assert_eq!(line(ctx, add(ctx, &[x, negate(ctx, two_y)])), "x - 2·y");
        assert_eq!(line(ctx, divide(ctx, x, two_y)), "x/(2·y)");
        assert_eq!(line(ctx, divide(ctx, negate(ctx, x), two)), "-x/2");
        let three_x = multiply(ctx, &[integer(ctx, 3), x]);
        assert_eq!(line(ctx, divide(ctx, three_x, two)), "3·x/2");
        let one = integer(ctx, 1);
        assert_eq!(
            line(ctx, divide(ctx, one, add(ctx, &[x, one]))),
            "1/(x + 1)"
        );
        assert_eq!(line(ctx, divide(ctx, x, power(ctx, y, two))), "x/y²");
        Ok(())
    });
}

#[test]
fn numbers() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        assert_eq!(line(ctx, integer(ctx, -2)), "-2");
        assert_eq!(line(ctx, fraction(ctx, -1, 2)), "-1/2");
        assert_eq!(line(ctx, add(ctx, &[x, fraction(ctx, -1, 2)])), "x - 1/2");
        assert_eq!(line(ctx, add(ctx, &[x, integer(ctx, -3)])), "x - 3");
        let big = power(ctx, integer(ctx, 2), integer(ctx, 70));
        assert_eq!(line(ctx, big), "1180591620717411303424");
        assert_eq!(
            line(ctx, add(ctx, &[x, negate(ctx, big)])),
            "x - 1180591620717411303424"
        );
        // Full zero chunks between significant digits must keep their padding.
        for exponent in [38, 154, 155] {
            let padded = format!("1{}7", "0".repeat(exponent - 1));
            let value = Integer::from_i64(10).power(exponent as u32, ctx.run())?;
            let coefficient = ctx.integer(value.add(&Integer::from_i64(7)))?;
            assert_eq!(line(ctx, coefficient), padded);
            assert_eq!(line(ctx, negate(ctx, coefficient)), format!("-{padded}"));
            assert_eq!(latex(ctx, coefficient), padded);
        }
        assert_eq!(line(ctx, integer(ctx, i64::MIN)), "-9223372036854775808");
        Ok(())
    });
}

#[test]
fn powers_and_roots() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let one = integer(ctx, 1);
        let x_plus_one = add(ctx, &[x, one]);
        assert_eq!(line(ctx, power(ctx, x, y)), "x^y");
        assert_eq!(line(ctx, power(ctx, x, add(ctx, &[y, one]))), "x^(y + 1)");
        assert_eq!(line(ctx, power(ctx, x, fraction(ctx, 1, 3))), "∛x");
        assert_eq!(line(ctx, power(ctx, x, fraction(ctx, 2, 3))), "x^(2/3)");
        assert_eq!(line(ctx, power(ctx, x, fraction(ctx, -3, 2))), "1/x^(3/2)");
        assert_eq!(line(ctx, sqrt(ctx, x_plus_one)), "√(x + 1)");
        assert_eq!(line(ctx, power(ctx, x, fraction(ctx, -1, 2))), "1/√x");
        assert_eq!(
            line(ctx, power(ctx, x_plus_one, integer(ctx, 2))),
            "(x + 1)²"
        );
        assert_eq!(line(ctx, power(ctx, x, integer(ctx, 10))), "x¹⁰");
        assert_eq!(line(ctx, power(ctx, integer(ctx, -2), x)), "(-2)^x");
        assert_eq!(line(ctx, power(ctx, fraction(ctx, 1, 2), x)), "(1/2)^x");
        assert_eq!(line(ctx, power(ctx, x, negate(ctx, y))), "x^(-y)");
        let sine = sin(ctx, x);
        let e = divide(ctx, power(ctx, sine, integer(ctx, 2)), x_plus_one);
        assert_eq!(line(ctx, e), "sin(x)²/(x + 1)");
        Ok(())
    });
}

#[test]
fn sums_print_by_degree_with_numbers_last() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let one = integer(ctx, 1);
        let square = power(ctx, x, integer(ctx, 2));
        assert_eq!(line(ctx, add(ctx, &[one, x, square])), "x² + x + 1");
        let cube = power(ctx, x, integer(ctx, 3));
        let xy = multiply(ctx, &[x, y]);
        assert_eq!(line(ctx, add(ctx, &[xy, cube])), "x³ + x·y");
        assert_eq!(line(ctx, add(ctx, &[sin(ctx, x), x])), "x + sin(x)");
        Ok(())
    });
}

#[test]
fn names_greek_letters_and_subscripts() {
    with_ctx(|ctx| {
        assert_eq!(line(ctx, symbol(ctx, "alpha")), "α");
        assert_eq!(line(ctx, symbol(ctx, "Omega")), "Ω");
        assert_eq!(line(ctx, symbol(ctx, "x_1")), "x₁");
        assert_eq!(line(ctx, symbol(ctx, "alpha_12")), "α₁₂");
        assert_eq!(line(ctx, symbol(ctx, "x_i")), "xᵢ");
        // No subscript form for `f`, `_`, or upper case: printed as written.
        assert_eq!(line(ctx, symbol(ctx, "x_f")), "x_f");
        assert_eq!(line(ctx, symbol(ctx, "x_1_2")), "x_1_2");
        assert_eq!(line(ctx, symbol(ctx, "x_N")), "x_N");
        assert_eq!(line(ctx, symbol(ctx, "alphabet")), "alphabet");
        assert_eq!(line(ctx, symbol(ctx, "x_alpha")), "x_alpha");
        assert_eq!(line(ctx, pi(ctx)), "π");
        Ok(())
    });
}

#[test]
fn decorations_use_combining_marks_and_scripts() {
    with_ctx(|ctx| {
        assert_eq!(line(ctx, decorated(ctx, "x", hat())), "x\u{302}");
        let underlined = Decorations {
            under: vec![Mark::Line, Mark::Line],
            ..Decorations::default()
        };
        assert_eq!(
            line(ctx, decorated(ctx, "A", underlined)),
            "A\u{332}\u{332}"
        );
        let carbon = Decorations {
            left_superscript: Some("14".into()),
            left_subscript: Some("6".into()),
            ..Decorations::default()
        };
        assert_eq!(line(ctx, decorated(ctx, "C", carbon)), "¹⁴₆C");
        let primed = Decorations {
            primes: 2,
            ..Decorations::default()
        };
        assert_eq!(line(ctx, decorated(ctx, "x", primed)), "x″");
        let both = Decorations {
            over: vec![Mark::Dot],
            ..Decorations::default()
        };
        assert_eq!(line(ctx, decorated(ctx, "theta_1", both)), "θ\u{307}₁");
        let g = named(ctx, "g", &[symbol(ctx, "x")]);
        assert_eq!(line(ctx, g), "g\u{302}(x)");
        Ok(())
    });
}

#[test]
fn guards_follow_the_value_after_two_spaces() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        assert_eq!(line(ctx, divide(ctx, x, x)), "1  (x ≠ 0)");
        let zero = integer(ctx, 0);
        let conditions = [not_equal(ctx, y, zero), not_equal(ctx, x, zero)];
        let e = ctx.guarded(add(ctx, &[x, y]), &conditions)?;
        assert_eq!(line(ctx, e), "x + y  (x ≠ 0, y ≠ 0)");
        Ok(())
    });
}

#[test]
fn relations_and_logic() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let (one, two) = (integer(ctx, 1), integer(ctx, 2));
        let less = call(ctx, BuiltinFunction::Less, &[x, one]);
        let at_least = call(ctx, BuiltinFunction::GreaterOrEqual, &[y, two]);
        let both = call(ctx, BuiltinFunction::And, &[less, at_least]);
        assert_eq!(line(ctx, both), "x < 1 ∧ y ≥ 2");
        let equal = call(ctx, BuiltinFunction::Equal, &[add(ctx, &[x, one]), y]);
        assert_eq!(line(ctx, equal), "x + 1 = y");
        let not = call(ctx, BuiltinFunction::Not, &[equal]);
        assert_eq!(line(ctx, not), "¬(x + 1 = y)");
        let either = call(ctx, BuiltinFunction::Or, &[both, not]);
        assert_eq!(line(ctx, either), "x < 1 ∧ y ≥ 2 ∨ ¬(x + 1 = y)");
        let nested = call(ctx, BuiltinFunction::And, &[either, less]);
        assert_eq!(line(ctx, nested), "(x < 1 ∧ y ≥ 2 ∨ ¬(x + 1 = y)) ∧ x < 1");
        let implies = call(ctx, BuiltinFunction::Implies, &[less, at_least]);
        assert_eq!(line(ctx, implies), "x < 1 ⇒ y ≥ 2");
        let reals = named(ctx, "Reals", &[]);
        assert_eq!(
            line(ctx, call(ctx, BuiltinFunction::Element, &[x, reals])),
            "x ∈ ℝ"
        );
        let truth = call(ctx, BuiltinFunction::True, &[]);
        assert_eq!(line(ctx, truth), "true");
        Ok(())
    });
}

#[test]
fn calls_tuples_and_holds() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        assert_eq!(line(ctx, named(ctx, "f", &[x, y])), "f(x, y)");
        assert_eq!(line(ctx, named(ctx, "f", &[])), "f()");
        assert_eq!(
            line(ctx, call(ctx, BuiltinFunction::Tuple, &[x, y])),
            "(x, y)"
        );
        assert_eq!(line(ctx, call(ctx, BuiltinFunction::Tuple, &[x])), "(x,)");
        let sine = ctx.function_value(BuiltinFunction::Sin.id())?;
        assert_eq!(line(ctx, sine), "sin");
        // A held piece prints transparently.
        let held = call(ctx, BuiltinFunction::Hold, &[x]);
        assert_eq!(line(ctx, add(ctx, &[held, x])), "x + x");
        let held_sum = call(ctx, BuiltinFunction::Hold, &[add(ctx, &[x, y])]);
        assert_eq!(line(ctx, multiply(ctx, &[held_sum, y])), "y·(x + y)");
        Ok(())
    });
}

#[test]
fn wide_decimal_chunks_preserve_internal_zeros_and_sign() {
    with_ctx(|ctx| {
        for digits in [
            "9223372036854775808",
            "-10000000000000000001",
            "7300000000000000000000000000000000000099",
            "1000000000000000000000000000000000000000000000000000000000",
        ] {
            let n = Integer::parse_decimal(digits, ctx.run()).unwrap();
            let expr = ctx.integer(n)?;
            assert_eq!(line(ctx, expr), digits);
            assert_eq!(latex(ctx, expr), digits);
        }
        Ok(())
    });
}

#[test]
fn printing_shared_occurrences_observes_the_time_budget() {
    with_ctx(|ctx| {
        let mut e = symbol(ctx, "x");
        for _ in 0..10 {
            e = call(ctx, BuiltinFunction::Tuple, &[e, e]);
        }
        let mut out = String::new();
        let error = ctx
            .with_time_budget(std::time::Duration::ZERO, |ctx| {
                verin_printing::write_text(ctx, e, verin_printing::Form::OneLine, &mut out)
            })
            .unwrap_err();
        assert!(matches!(error.kind, ErrorKind::Interrupted { .. }));
        Ok(())
    });
}

#[test]
fn printing_a_wide_lambda_checks_the_budget_while_naming_parameters() {
    with_ctx(|ctx| {
        // The body is a leaf, so a node-visit counter cannot account for
        // the work of allocating and printing all the parameter names.
        let lambda = ctx.lambda(4096, symbol(ctx, "x"))?;
        let mut output = String::new();
        let error = ctx
            .with_time_budget(std::time::Duration::ZERO, |ctx| {
                verin_printing::write_text(ctx, lambda, verin_printing::Form::OneLine, &mut output)
            })
            .unwrap_err();
        assert!(matches!(error.kind, ErrorKind::Interrupted { .. }));
        Ok(())
    });
}
