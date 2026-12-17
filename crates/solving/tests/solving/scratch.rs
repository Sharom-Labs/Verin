use crate::support::*;

#[test]
fn scratch() {
    let examples: &[(&[(&str, &str)], &str, &str)] = &[
        (&[], "x^2 - 4", "x"),
        (&[], "x^3 - x - 1", "x"),
        (&[("x", "Reals")], "x^3 - x - 1", "x"),
        (&[], "a*x - 1", "x"),
        (&[], "a*x^2 + b*x + c", "x"),
        (&[], "x + y = 3 ∧ x - y = 1", "x, y"),
        (&[], "x + y - 1", "x, y"),
        (&[], "a*x + b - 3*x - 5", "a, b"),
        (&[], "a^2 - 1 = 0 ∧ b - a - 2 = 0", "a, b"),
        (&[], "x^2 + y^2 - 4 = 0 ∧ x*y - 1 = 0", "x, y"),
        (&[], "sin(x)", "x"),
        (&[], "exp(x) - a", "x"),
        (&[("x", "Reals")], "exp(x) - a", "x"),
        (&[], "x*cos(x) - x^2", "x"),
        (&[], "(x + 1)/y", "x"),
        (&[], "x/(x - 1)", "x"),
        (&[], "x^5 - x + 1", "x"),
        (&[], "a*x + y = 1 ∧ x + y = 2", "x, y"),
        (&[("r", "Reals"), ("x", "Reals")], "x^2 + r", "x"),
    ];
    for (symbols, input, unknowns) in examples {
        let out = std::panic::catch_unwind(|| solved_declared(symbols, input, unknowns));
        match out {
            Ok(text) => println!("{input}  →  {text}"),
            Err(_) => println!("{input}  →  PANIC"),
        }
    }
}

#[test]
fn scratch_groebner() {
    use cedar::*;
    with_plain_ctx(|ctx| {
        let e = |t: &str| Value::Expr(parse(ctx, t));
        let r = ctx.call_named(
            "groebner_basis",
            &[
                Value::List(vec![e("x^2 + y^2 - 4"), e("x*y - 1")]),
                Value::List(vec![e("x"), e("y")]),
                Value::Text("lexicographic".into()),
                Value::Nothing,
            ],
        );
        println!("{r:?}");
        let r = ctx.call_named(
            "is_zero_dimensional",
            &[
                Value::List(vec![e("x^2 + y^2 - 4"), e("x*y - 1")]),
                Value::List(vec![e("x"), e("y")]),
                Value::Nothing,
            ],
        );
        println!("{r:?}");
        let r = ctx.call_named("all_roots", &[e("y^4 - 4*y^2 + 1"), e("y")]);
        if let Ok(Value::List(items)) = &r {
            for i in items {
                if let Value::Expr(x) = i {
                    println!("{}", text(ctx, *x));
                }
            }
        }
        Ok(())
    });
}
