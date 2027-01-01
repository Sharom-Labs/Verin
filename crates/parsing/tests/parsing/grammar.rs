use verin_kernel::*;

use crate::support::*;

#[test]
fn arithmetic_with_ascii_and_unicode_operators() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let two = integer(ctx, 2);
        let square = power(ctx, x, two);
        for text in ["x^2", "x**2", "x²"] {
            assert_eq!(parse(ctx, text), square, "{text}");
        }
        let product = multiply(ctx, &[two, x, y]);
        for text in ["2*x*y", "2·x·y", "2×x×y", "2⋅x*y"] {
            assert_eq!(parse(ctx, text), product, "{text}");
        }
        let difference = add(ctx, &[x, negate(ctx, y)]);
        assert_eq!(parse(ctx, "x - y"), difference);
        assert_eq!(parse(ctx, "x − y"), difference);
        assert_eq!(parse(ctx, "x/y"), divide(ctx, x, y));
        assert_eq!(parse(ctx, "x ÷ y"), divide(ctx, x, y));
        assert_eq!(parse(ctx, "1/2"), fraction(ctx, 1, 2));
        assert_eq!(parse(ctx, "-7"), integer(ctx, -7));
        let big = Integer::parse_decimal(
            "123456789012345678901234567890",
            &verin_execution::Run::unlimited(),
        )
        .unwrap();
        assert_eq!(
            parse(ctx, "123456789012345678901234567890"),
            ctx.integer(big.clone())?
        );
        assert_eq!(
            parse(ctx, "-123456789012345678901234567890"),
            ctx.integer(big.negate())?
        );
        assert_eq!(parse(ctx, "x⁻¹"), power(ctx, x, integer(ctx, -1)));
        assert_eq!(
            parse(ctx, "x⁽ʸ⁺¹⁾"),
            power(ctx, x, add(ctx, &[y, integer(ctx, 1)]))
        );
        Ok(())
    });
}

#[test]
fn precedence_and_associativity() {
    with_ctx(|ctx| {
        let (x, y, z) = (symbol(ctx, "x"), symbol(ctx, "y"), symbol(ctx, "z"));
        let two = integer(ctx, 2);
        // Power binds tighter than a leading minus, and to the right.
        assert_eq!(parse(ctx, "-x^2"), negate(ctx, power(ctx, x, two)));
        assert_eq!(parse(ctx, "-2^2"), integer(ctx, -4));
        assert_eq!(parse(ctx, "x^y^z"), power(ctx, x, power(ctx, y, z)));
        assert_eq!(parse(ctx, "x^-y"), power(ctx, x, negate(ctx, y)));
        assert_eq!(parse(ctx, "x/y/z"), divide(ctx, divide(ctx, x, y), z));
        assert_eq!(
            parse(ctx, "x + y·z"),
            add(ctx, &[x, multiply(ctx, &[y, z])])
        );
        assert_eq!(
            parse(ctx, "(x + y)·z"),
            multiply(ctx, &[add(ctx, &[x, y]), z])
        );
        let root = power(ctx, add(ctx, &[x, integer(ctx, 1)]), fraction(ctx, 1, 2));
        assert_eq!(parse(ctx, "√(x + 1)"), root);
        assert_eq!(parse(ctx, "∛x"), power(ctx, x, fraction(ctx, 1, 3)));
        // Long chains still respect term signs, reciprocal factors and precedence.
        assert_eq!(
            parse(ctx, "x*2*3*5*7/6 + x + x - y + z - z"),
            add(
                ctx,
                &[multiply(ctx, &[integer(ctx, 37), x]), negate(ctx, y)]
            ),
        );
        Ok(())
    });
}

#[test]
fn equations_and_conditions() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let one = integer(ctx, 1);
        assert_eq!(
            parse(ctx, "x = 1"),
            call(ctx, BuiltinFunction::Equal, &[x, one])
        );
        let not_equal = call(ctx, BuiltinFunction::NotEqual, &[x, one]);
        assert_eq!(parse(ctx, "x ≠ 1"), not_equal);
        assert_eq!(parse(ctx, "x != 1"), not_equal);
        let at_most = call(ctx, BuiltinFunction::LessOrEqual, &[x, one]);
        assert_eq!(parse(ctx, "x ≤ 1"), at_most);
        assert_eq!(parse(ctx, "x <= 1"), at_most);
        let less = call(ctx, BuiltinFunction::Less, &[x, y]);
        let chain = call(
            ctx,
            BuiltinFunction::And,
            &[call(ctx, BuiltinFunction::Less, &[one, x]), less],
        );
        assert_eq!(parse(ctx, "1 < x < y"), chain);
        let not = call(ctx, BuiltinFunction::Not, &[less]);
        let implication = call(ctx, BuiltinFunction::Implies, &[not, at_most]);
        assert_eq!(parse(ctx, "¬(x < y) ⇒ x ≤ 1"), implication);
        let either = call(
            ctx,
            BuiltinFunction::Or,
            &[less, call(ctx, BuiltinFunction::And, &[at_most, not_equal])],
        );
        assert_eq!(parse(ctx, "x < y ∨ x ≤ 1 ∧ x ≠ 1"), either);
        Ok(())
    });
}

#[test]
fn guards_tuples_and_calls() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let zero = integer(ctx, 0);
        let condition = call(ctx, BuiltinFunction::NotEqual, &[x, zero]);
        let guarded = ctx.guarded(integer(ctx, 1), &[condition])?;
        assert_eq!(parse(ctx, "1  (x ≠ 0)"), guarded);
        assert_eq!(
            parse(ctx, "(x, y)"),
            call(ctx, BuiltinFunction::Tuple, &[x, y])
        );
        assert_eq!(parse(ctx, "(x,)"), call(ctx, BuiltinFunction::Tuple, &[x]));
        assert_eq!(parse(ctx, "()"), call(ctx, BuiltinFunction::Tuple, &[]));
        assert_eq!(parse(ctx, "sin(x)"), call(ctx, BuiltinFunction::Sin, &[x]));
        assert_eq!(parse(ctx, "f(x, y)"), named(ctx, "f", &[x, y]));
        assert_eq!(parse(ctx, "f()"), named(ctx, "f", &[]));
        assert_eq!(parse(ctx, "π"), named(ctx, "pi", &[]));
        assert_eq!(
            parse(ctx, "sin"),
            ctx.function_value(BuiltinFunction::Sin.id())?
        );
        Ok(())
    });
}

#[test]
fn hold_keeps_the_text_as_written() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let held = parse_held(ctx, "x + x");
        assert_eq!(held, add(ctx, &[hold(ctx, x), hold(ctx, x)]));
        assert_eq!(line(ctx, held), "x + x");
        let numbers = parse_held(ctx, "2·3 - 1");
        assert_eq!(line(ctx, numbers), "2·3 - 1");
        let quotient = parse_held(ctx, "x/x");
        assert_eq!(line(ctx, quotient), "x/x");
        assert_eq!(parse(ctx, "x + x"), multiply(ctx, &[integer(ctx, 2), x]));
        Ok(())
    });
}

#[test]
fn lexical_calls_keep_outer_values_and_guards() {
    with_ctx(|ctx| {
        for (input, expected) in [
            ("(sin)(0)", "sin(0)"),
            ("(x ↦ (y ↦ x-y))(7)(2)", "5"),
            ("(x ↦ (y ↦ (z ↦ z-y)(x)))(7)(2)", "5"),
            ("(x ↦ 3)(y/y)", "3  (y ≠ 0)"),
            ("(x ↦ 1  (x ≠ 0))(2)", "1  (2 ≠ 0)"),
        ] {
            assert_eq!(parse(ctx, input), parse(ctx, expected), "{input}");
        }
        Ok(())
    });
}

#[test]
fn a_nonterminating_lexical_call_returns_an_error() {
    with_ctx(|ctx| {
        let error = parse_error(ctx, "(f ↦ f(f))((f ↦ f(f)))");
        assert!(error.message.contains("levels deep"), "{}", error.message);
        Ok(())
    });
}

#[test]
fn a_recursive_function_is_computed() {
    recursive_count(70);
}

#[test]
#[cfg(not(target_family = "wasm"))]
#[ignore = "slow: recursive applications beyond the former debug limit"]
fn recursive_applications_have_room_for_deep_bodies() {
    recursive_count(500);
}

fn recursive_count(depth: i64) {
    with_ctx(|ctx| {
        let count = "((r, n) ↦ Piecewise((0, n ≤ 0), otherwise=r(r, n - 1) + 1))";
        let text = format!("{count}({count}, {depth})");
        assert_eq!(parse(ctx, &text), integer(ctx, depth));
        Ok(())
    });
}

#[test]
fn implicit_multiplication_raises_and_says_what_to_write() {
    with_ctx(|ctx| {
        for (text, advice) in [
            ("2x", "write 2*x"),
            ("x y", "write x*y, or x(y) for a call"),
            ("2 (x + 1)", "write * between the two factors"),
            ("(x + 1)(x - 1)", "write * between the two factors"),
            (
                "sin (x)",
                "write sin(...) with no space for a call, or sin*(...)",
            ),
        ] {
            let error = parse_error(ctx, text);
            assert!(
                matches!(error.kind, ErrorKind::InvalidArgument { .. }),
                "{text}"
            );
            assert!(
                error.message.contains("implicit multiplication"),
                "{text}: {}",
                error.message
            );
            assert!(error.message.contains(advice), "{text}: {}", error.message);
        }
        Ok(())
    });
}

#[test]
fn ambiguous_and_unsupported_notation_raises() {
    with_ctx(|ctx| {
        for (text, advice) in [
            ("x == 1", "write '=' for an equation"),
            ("x => 1", "'⇒' for implies, or '>='"),
            ("1.5", "write the exact fraction 15/10"),
            ("√x²", "write √(x²) for the root of a power, or (√x)²"),
            ("x & y", "'∧'"),
            ("x +", "the text ended where a value was expected"),
            ("(x", "expected ')'"),
            ("x)", "expected the end of the text"),
            ("x @ y", "the character '@' is not understood"),
            ("#0 + 1", "a slot is '#' and its number from 1"),
            ("# + 1", "a slot is '#' and its number from 1"),
            ("(#1 ↦ #1", "needs its closing ')'"),
        ] {
            let error = parse_error(ctx, text);
            assert!(error.message.contains(advice), "{text}: {}", error.message);
        }
        Ok(())
    });
}

#[test]
fn lambdas_number_their_slots_from_one() {
    with_ctx(|ctx| {
        let lambda = parse(ctx, "(#1, #2 ↦ #2)");
        let NodeView::Lambda { arity, body } = ctx.view(lambda)? else {
            panic!("not a lambda");
        };
        assert_eq!(arity, 2);
        assert_eq!(body, ctx.slot(1)?);
        assert_eq!(parse(ctx, "((#1, #2) ↦ #2)"), lambda);
        // Slots out of order are a tuple, not a lambda's parameters.
        let error = parse_error(ctx, "(#2 ↦ #2)");
        assert!(!error.message.is_empty());
        Ok(())
    });
}

#[test]
#[ignore = "slow: exercises the full expression depth budget"]
fn recursive_syntax_is_bounded_even_before_a_node_is_constructed() {
    with_ctx(|ctx| {
        for (prefix, atom, suffix) in [
            ("(", "x", ")"),
            ("(t ↦ ", "x", ")"),
            ("x^", "x", ""),
            ("-", "x", ""),
            ("√", "x", ""),
            ("¬", "x < y", ""),
            ("x < y ⇒ ", "x < y", ""),
        ] {
            let text = prefix.repeat(21_000) + atom + &suffix.repeat(21_000);
            let error = parse_error(ctx, &text);
            assert!(matches!(error.kind, ErrorKind::InvalidArgument { .. }));
            assert!(error.message.contains("nesting"), "{prefix}: {error}");
        }
        // Sibling implications do not form a right-associated chain.
        let siblings = ["x<y ⇒ y<x"; 40].join(", ");
        parse(ctx, &format!("f({siblings})"));
        // Neither long flat sums nor sequential groups are deep.
        assert_eq!(parse(ctx, &("(1)+".repeat(100) + "1")), integer(ctx, 101));
        Ok(())
    });
}

#[test]
#[cfg(not(target_family = "wasm"))]
fn ordinary_nested_mathematics_round_trips() {
    nested_round_trip("(1+x*".repeat(40) + "x" + &")".repeat(40));
    nested_round_trip("√".repeat(100) + "x");
}

#[test]
#[cfg(not(target_family = "wasm"))]
fn continued_fraction_round_trips() {
    nested_round_trip("(x+1/".repeat(100) + "x" + &")".repeat(100));
}

#[test]
#[cfg(not(target_family = "wasm"))]
fn repeated_calls_round_trip() {
    nested_round_trip("sin(".repeat(100) + "x" + &")".repeat(100));
}

#[test]
#[cfg(not(target_family = "wasm"))]
fn repeated_implications_round_trip() {
    nested_round_trip("x<y ⇒ ".repeat(100) + "y<x");
}

#[cfg(not(target_family = "wasm"))]
fn nested_round_trip(text: String) {
    with_ctx(|ctx| {
        let e = parse(ctx, &text);
        assert_eq!(parse(ctx, &line(ctx, e)), e);
        Ok(())
    });
}

#[test]
#[cfg(not(target_family = "wasm"))]
#[ignore = "slow: parse and print ten thousand nested binders"]
fn deep_binders_preserve_the_innermost_slot() {
    with_ctx(|ctx| {
        let text = "(t ↦ ".repeat(10_000) + "t" + &")".repeat(10_000);
        let e = parse(ctx, &text);
        let printed = line(ctx, e);
        assert_eq!(printed.matches('↦').count(), 10_000);
        assert_eq!(parse(ctx, &printed), e);
        Ok(())
    });
}

#[test]
fn repeated_conjunctions_have_the_same_arguments_as_a_flat_chain() {
    with_ctx(|ctx| {
        let test = parse(ctx, "x < y");
        let mut conjunction = test;
        for _ in 1..100 {
            conjunction = ctx.construct_builtin(BuiltinFunction::And, &[conjunction, test])?;
        }
        assert_eq!(conjunction, parse(ctx, &["x < y"; 100].join(" ∧ ")));
        Ok(())
    });
}

#[test]
#[cfg(not(target_family = "wasm"))]
fn implication_depth_crosses_a_byte_without_wrapping() {
    with_ctx(|ctx| {
        let test = parse(ctx, "x < y");
        let mut implication = test;
        for _ in 0..256 {
            implication = ctx.construct_builtin(BuiltinFunction::Implies, &[test, implication])?;
        }
        assert_eq!(implication, parse(ctx, &["x < y"; 257].join(" ⇒ ")));
        Ok(())
    });
}

#[test]
fn a_root_covers_the_arguments_right_after_its_operand() {
    with_ctx(|ctx| {
        for (bare, grouped) in [
            ("√(t ↦ t + 1)(x)", "√((t ↦ t + 1)(x))"),
            ("√√(t ↦ t + 1)(x)", "√(√((t ↦ t + 1)(x)))"),
            ("(t ↦ t + 1)(x)²", "((t ↦ t + 1)(x))²"),
        ] {
            assert_eq!(parse(ctx, bare), parse(ctx, grouped), "{bare}");
        }
        Ok(())
    });
}
