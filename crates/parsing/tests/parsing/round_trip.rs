//! `parse(to_text(e)) == e`: the parser reads everything the one-line form
//! prints, for seeded random expressions.

use verin_api::{ParseOptions, ParsingOperations};
use verin_kernel::*;

use crate::support::*;

/// A small deterministic generator (no outside crates).
struct Generator(u64);

impl Generator {
    fn below(&mut self, bound: u64) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (self.0 >> 33) % bound
    }

    fn small(&mut self) -> i64 {
        self.below(13) as i64 - 6
    }
}

/// A random expression of symbols, small integers, rationals, sums,
/// products, and powers, `depth` levels deep at most.
fn random(ctx: &Ctx<'_>, generator: &mut Generator, depth: u32) -> Expr {
    let symbols = ["x", "y", "z", "alpha", "x_1"];
    let choice = if depth == 0 {
        generator.below(3)
    } else {
        generator.below(8)
    };
    match choice {
        0 => symbol(ctx, symbols[generator.below(symbols.len() as u64) as usize]),
        1 => integer(ctx, generator.small()),
        2 => {
            let denominator = generator.below(5) as i64 + 1;
            fraction(ctx, generator.small(), denominator)
        }
        3 | 4 => {
            let count = generator.below(3) + 2;
            let items: Vec<Expr> = (0..count)
                .map(|_| random(ctx, generator, depth - 1))
                .collect();
            if choice == 3 {
                add(ctx, &items)
            } else {
                multiply(ctx, &items)
            }
        }
        5 => {
            let base = random(ctx, generator, depth - 1);
            let exponent = match generator.below(3) {
                0 => integer(ctx, generator.small()),
                1 => fraction(ctx, generator.small(), generator.below(4) as i64 + 2),
                _ => random(ctx, generator, depth - 1),
            };
            // Undefined powers such as 0^-1 raise at construction: skip them.
            ctx.power(base, exponent).unwrap_or(base)
        }
        7 => {
            let relations = [
                BuiltinFunction::Greater,
                BuiltinFunction::Equal,
                BuiltinFunction::NotEqual,
            ];
            let mut arguments = Vec::new();
            for _ in 0..generator.below(3) + 1 {
                arguments.push(random(ctx, generator, depth - 1));
                let relation = relations[generator.below(3) as usize];
                let left = random(ctx, generator, depth - 1);
                arguments.push(call(
                    ctx,
                    relation,
                    &[left, integer(ctx, generator.small())],
                ));
            }
            if generator.below(2) == 0 {
                arguments.push(random(ctx, generator, depth - 1));
                arguments.push(call(ctx, BuiltinFunction::True, &[]));
            }
            ctx.construct_builtin(BuiltinFunction::Piecewise, &arguments)
                .unwrap_or_else(|_| integer(ctx, 0))
        }
        _ => {
            let value = random(ctx, generator, depth - 1);
            let zero = integer(ctx, 0);
            let variable = symbol(ctx, symbols[generator.below(2) as usize]);
            let condition = call(ctx, BuiltinFunction::NotEqual, &[variable, zero]);
            ctx.guarded(value, &[condition]).unwrap_or(value)
        }
    }
}

fn round_trips(seed: u64, count: u32, depth: u32) {
    with_ctx(|ctx| {
        let mut generator = Generator(seed);
        for _ in 0..count {
            let e = random(ctx, &mut generator, depth);
            let text = line(ctx, e);
            // A zero beside a factor the product rule can't see through (a
            // piecewise value) stays unfolded, with the other numbers: the
            // one-line form has no spelling for such a product yet.
            if text.contains("0·") {
                continue;
            }
            let back =
                match ctx.call_named("parse", &[Value::Text(text.clone()), Value::Bool(false)]) {
                    Ok(Value::Expr(back)) => back,
                    other => panic!("{text:?} did not parse back: {other:?}"),
                };
            assert_eq!(back, e, "{text:?} parsed back as {:?}", line(ctx, back));
        }
        Ok(())
    });
}

#[test]
fn shallow_expressions_round_trip() {
    round_trips(0xceda, 24, 2);
}

#[test]
#[ignore = "slow: property sweep over 2,000 deeper expressions"]
fn deeper_expressions_round_trip() {
    for seed in 0..20 {
        round_trips(seed, 100, 4);
    }
}

#[test]
fn printed_examples_round_trip() {
    with_ctx(|ctx| {
        for text in [
            "x² + π·√2 + 1/2",
            "1  (x ≠ 0)",
            "x - 2·y",
            "x/(2·y)",
            "-x/2",
            "1/√x",
            "x^(y + 1)",
            "sin(x)²/(x + 1)",
            "x < 1 ∧ y ≥ 2 ∨ ¬(x + 1 = y)",
            "(x, y)",
            "¹⁴₆C + x̂′₁",
            "(-2)^x",
            "1/x^(3/2)",
            "x ∈ ℝ",
            "x_alpha + xᵢⱼ",
            "Piecewise((1, x ≠ 0), otherwise=0)",
            "Piecewise((x, x > 1), ((1/x  (x ≠ 0)), y = 2))",
            "Piecewise((x, x > 1), otherwise=(1/y  (y ≠ 0)))",
            "Piecewise((1, x > 0), otherwise=2) + 1",
            "(t ↦ t² + 1)",
            "((t, u) ↦ t + 2·u)",
            "f((t ↦ -y + t), #1)",
        ] {
            let e = parse(ctx, text);
            assert_eq!(line(ctx, e), text);
        }
        Ok(())
    });
}

#[test]
fn lexical_names_avoid_free_names_and_round_trip_at_each_depth() {
    with_ctx(|ctx| {
        for source in [
            "(#1 ↦ #1² + 1)",
            "(u ↦ (v ↦ t + u·v))",
            "((t, u) ↦ (v ↦ (t + u)·v + #1))",
        ] {
            let e = parse(ctx, source);
            assert_eq!(parse(ctx, &line(ctx, e)), e);
        }
        let value = parse(ctx, "(p ↦ (q ↦ t + p·q))");
        assert!(line(ctx, value).starts_with("(u ↦ (v ↦ "));
        Ok(())
    });
}

/// Symbols, integers, sums, products, and integer powers: the part of the
/// code form that is also math text (`**`, `*`, `/`), so the parser can
/// check it without Python.
fn random_polynomial(ctx: &Ctx<'_>, generator: &mut Generator, depth: u32) -> Expr {
    let symbols = ["x", "y", "alpha", "x_1"];
    match if depth == 0 {
        generator.below(2)
    } else {
        generator.below(5)
    } {
        0 => symbol(ctx, symbols[generator.below(symbols.len() as u64) as usize]),
        1 => integer(ctx, generator.small()),
        choice @ (2 | 3) => {
            let count = generator.below(3) + 2;
            let items: Vec<Expr> = (0..count)
                .map(|_| random_polynomial(ctx, generator, depth - 1))
                .collect();
            if choice == 2 {
                add(ctx, &items)
            } else {
                multiply(ctx, &items)
            }
        }
        _ => {
            let base = random_polynomial(ctx, generator, depth - 1);
            let exponent = integer(ctx, generator.small());
            ctx.power(base, exponent).unwrap_or(base)
        }
    }
}

#[test]
fn code_form_reads_back_where_it_is_math_text() {
    with_ctx(|ctx| {
        let mut generator = Generator(0xc0de);
        for _ in 0..12 {
            let e = random_polynomial(ctx, &mut generator, 3);
            let text =
                match ctx.call_named("to_text", &[Value::Expr(e), Value::Text("code".into())])? {
                    Value::Text(text) => text,
                    other => panic!("{other:?}"),
                };
            // Numbers alone are `Integer(...)` and `Rational(...)` calls, and
            // guards are `.assume`: Python only.
            if text.contains("Integer(") || text.contains("Rational(") || text.contains(".assume(")
            {
                continue;
            }
            assert_eq!(parse(ctx, &text), e, "{text:?}");
        }
        Ok(())
    });
}

#[test]
fn pending_values_are_forced_when_printed() {
    with_ctx(|ctx| {
        let pending = ctx.pending(PendingSpec {
            operation: ctx.operation("parse").unwrap(),
            arguments: vec![Value::Text("x + 1".into()), Value::Bool(false)],
            settings: ctx.settings().clone(),
            facts: Facts::default(),
        })?;
        assert_eq!(line(ctx, pending), "x + 1");
        Ok(())
    });
}

#[test]
fn piecewise_text_is_checked() {
    with_ctx(|ctx| {
        for (text, message) in [
            ("Piecewise(otherwise=1, (x, x > 0))", "comes last"),
            ("Piecewise((x, x > 0, y))", "(value, condition) pair"),
            ("Piecewise(x)", "pairs and then otherwise"),
            ("Piecewise()", "at least one branch"),
        ] {
            let error = parse_error(ctx, text);
            assert!(error.message.contains(message), "{text}: {}", error.message);
        }
        // Lowercase is the registered function, with flat arguments.
        assert_eq!(
            parse(ctx, "piecewise(1, x ≠ 0, 0, true)"),
            parse(ctx, "Piecewise((1, x ≠ 0), otherwise=0)")
        );
        Ok(())
    });
}

/// Infinities print as text the parser reads back to the same value, and
/// the code-form names parse too.
#[test]
fn infinities_round_trip() {
    with_ctx(|ctx| {
        for text in [
            "∞",
            "-∞",
            "complex_infinity",
            "x + ∞",
            "x - ∞",
            "x·∞",
            "x·(-∞)",
            "√(-∞)",
            "x^(-∞)",
            "x^∞",
        ] {
            let e = parse(ctx, text);
            assert_eq!(line(ctx, e), text);
            assert_eq!(parse(ctx, &line(ctx, e)), e, "{text}");
        }
        assert_eq!(parse(ctx, "infinity"), parse(ctx, "∞"));
        assert_eq!(parse(ctx, "-infinity"), parse(ctx, "-∞"));
        assert_eq!(parse(ctx, "2 - ∞"), parse(ctx, "-∞"));
        assert_eq!(parse(ctx, "1/∞"), integer(ctx, 0));
        Ok(())
    })
}

#[test]
fn a_quantifier_binds_its_own_symbol_inside_a_lambda() {
    with_ctx(|ctx| {
        let inner = "for_all(x, x + y = 0)";
        let lambda = parse(ctx, &format!("(x ↦ {inner})"));
        assert_eq!(lambda, ctx.lambda(1, parse(ctx, inner))?);
        // The parameter is itself again after the quantifier, and other
        // parameters keep their places in it.
        let both = parse(ctx, "((x, y) ↦ f(for_all(x, x + y = 0), x))");
        let (one, two) = (parse(ctx, "1"), parse(ctx, "2"));
        assert_eq!(
            ctx.apply(both, &[one, two])?,
            parse(ctx, "f(for_all(x, x + 2 = 0), 1)")
        );
        for e in [lambda, both, parse(ctx, "(x ↦ exists(t, t + x = 0))")] {
            assert_eq!(parse(ctx, &line(ctx, e)), e);
        }
        Ok(())
    });
}

#[test]
fn applying_a_written_function_does_not_capture() {
    with_ctx(|ctx| {
        assert_eq!(
            parse(ctx, "(x ↦ (y ↦ x + 2·y))(y)"),
            parse(ctx, "(t ↦ y + 2·t)")
        );
        let options = ParseOptions::default();
        let error = ctx.parse("(x ↦ for_all(k, x + k = 0))(k)", options);
        assert!(matches!(
            error.unwrap_err().kind,
            ErrorKind::InvalidArgument { .. }
        ));
        Ok(())
    });
}
