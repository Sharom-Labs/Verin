use std::{hint::black_box, sync::Arc};
use verin::{BuiltinFunction as B, *};

fn source(shape: &str, n: usize) -> String {
    let (open, core, close) = match shape {
        "sum" => ("(x+sin(", "x", "))"),
        "product" => ("(x*sin(", "x", "))"),
        "power" => ("(x^", "x", ")"),
        "function" => ("sin(", "x", ")"),
        "lambda" => ("(t ↦ ", "x", ")"),
        "condition" => ("(x<y ⇒ ", "y<x", ")"),
        _ => unreachable!(),
    };
    open.repeat(n) + core + &close.repeat(n)
}

fn build(c: &Ctx<'_>, shape: &str, n: usize, x: Expr, mut e: Expr) -> Result<Expr, Error> {
    let y = c.symbol("y", Default::default())?;
    let guard = c.construct_builtin(B::Less, &[x, y])?;
    if shape == "condition" {
        e = c.construct_builtin(B::Less, &[y, e])?;
    }
    for _ in 0..n {
        e = match shape {
            "sum" => c.add(x, c.construct_builtin(B::Sin, &[e])?)?,
            "product" => c.multiply(x, c.construct_builtin(B::Sin, &[e])?)?,
            "power" => c.power(x, e)?,
            "function" => c.construct_builtin(B::Sin, &[e])?,
            "lambda" => c.lambda(1, e)?,
            "condition" => c.construct_builtin(B::Implies, &[guard, e])?,
            _ => unreachable!(),
        };
    }
    Ok(e)
}
pub fn probe(op: &str, shape: &str, n: usize) -> Result<(), Error> {
    let w = Workspace::new(verin::registry());
    w.run(
        Arc::new(Settings::default()),
        &Run::unlimited(),
        |c| -> Result<(), Error> {
            let x = c.symbol("x", Default::default())?;
            let y = c.symbol("z", Default::default())?;
            if op == "parse" {
                let s = source(shape, n);
                eprintln!("operation");
                c.parse(&s, Default::default())?;
                return Ok(());
            }
            if op == "rust" {
                eprintln!("operation");
            }
            let e = build(c, shape, n, x, x)?;
            let second = if op == "compare" {
                build(c, shape, n, x, y)?
            } else {
                y
            };
            let bytes = if op == "load" {
                verin_storage::encode_expression(c, e)?
            } else {
                vec![]
            };
            if op != "rust" {
                eprintln!("operation");
            }
            match op {
                "rust" | "free" => {}
                "print" => {
                    black_box(c.to_text(e, Default::default())?);
                }
                "latex" | "pretty" | "code" => {
                    let form = ToTextForm::from_name(op).unwrap();
                    black_box(c.to_text(
                        e,
                        ToTextOptions {
                            form: Some(form),
                            ..Default::default()
                        },
                    )?);
                }
                "count" => {
                    c.operation_count(e, Default::default())?;
                }
                "assume" => {
                    let positive =
                        c.construct_builtin(B::Greater, &[x, c.integer(Integer::ZERO)?])?;
                    c.assume(e, positive, Default::default())?;
                }
                "replace" => {
                    c.replace_matching(
                        e,
                        &[x],
                        ReplaceMatchingOptions {
                            becomes: Some(y),
                            ..Default::default()
                        },
                    )?;
                }
                "series" => {
                    c.series_expansion(
                        e,
                        x,
                        SeriesExpansionOptions {
                            up_to: Some(c.integer(Integer::ONE)?),
                            ..Default::default()
                        },
                    )?;
                }
                "limit" => {
                    c.limit(
                        e,
                        x,
                        LimitOptions {
                            to: Some(c.integer(Integer::ZERO)?),
                            ..Default::default()
                        },
                    )?;
                }
                "solve" => {
                    c.solve(e, &[x], Default::default())?;
                }
                "compare" => {
                    let _ = black_box(c.compare(e, second));
                }
                "hash" => {
                    black_box(c.content_hash(e));
                }
                "substitute" => {
                    c.substitute(e, &[(x, y)], Default::default())?;
                }
                "apply" => {
                    c.apply(c.lambda(1, e)?, &[y])?;
                }
                "differentiate" => {
                    c.derivative(e, x, Default::default())?;
                }
                "expand" => {
                    c.force(c.expand(e, Default::default())?)?;
                }
                "factor" => {
                    c.factor(e, Default::default())?;
                }
                "simplify" => {
                    c.simplify(e, Default::default())?;
                }
                "evaluate" => {
                    c.numeric(e, Default::default())?;
                }
                "save" => {
                    black_box(verin_storage::encode_expression(c, e)?);
                }
                "load" => {
                    verin_storage::decode_expression(c, &bytes)?;
                }
                "lean" => {
                    let eq = c.claim_call(B::Equal, &[e, e])?;
                    let cert = verin_checking::rewrite_chain(c, eq, &[])?;
                    black_box(verin_checking::lean::to_lean(c, &cert, "depth")?);
                }
                _ => unreachable!(),
            }
            Ok(())
        },
    )?;
    drop(w);
    Ok(())
}
