//! Retired instructions of single constructions, for comparing two builds of
//! the kernel's construction loop: calls a rule keeps, calls it changes with
//! small and large arguments, and sums, products, and powers. Building the
//! arguments and the first call of each kind are not counted.

use std::hint::black_box;
use std::sync::Arc;

use verin::*;
use verin_test_counters::process_counters;

fn instructions() -> u64 {
    process_counters()
        .instructions
        .expect("instruction counter")
}

fn measure<T>(count: usize, mut run: impl FnMut() -> T) -> u64 {
    run();
    let before = instructions();
    for _ in 0..count {
        black_box(run());
    }
    (instructions() - before) / count as u64
}

/// The changed calls: the same construction again and again. A changed call
/// is never settled, so its rule runs each time.
fn changed(ctx: &Ctx<'_>) -> Result<Vec<(String, u64)>, Error> {
    let parse = |text: &str| ctx.parse(text, Default::default());
    let set = |name: &str| parse(name);
    for (name, domain) in [
        ("x", "Complexes"),
        ("y", "Complexes"),
        ("r", "Reals"),
        ("p", "PositiveReals"),
        ("n", "Integers"),
    ] {
        ctx.symbol(
            name,
            SymbolOptions {
                domain: Some(set(domain)?),
                ..Default::default()
            },
        )?;
    }
    let long = (1..=200)
        .map(|k| format!("x**{k}*y"))
        .collect::<Vec<_>>()
        .join(" + ");
    let mut rows = Vec::new();
    for (function, arguments) in [
        ("sin", vec!["0"]),
        ("exp", vec!["0"]),
        ("sin", vec!["pi/6"]),
        ("cos", vec!["-x"]),
        ("sin", vec!["-x"]),
        ("sin", vec!["-x*y"]),
        ("cos", vec!["x + 2*pi"]),
        ("tan", vec!["x + pi"]),
        ("exp", vec!["log(x)"]),
        ("log", vec!["exp(r)"]),
        ("tan", vec!["arctan(x)"]),
        ("arctan", vec!["-1/x"]),
        ("abs", vec!["-3*x*y"]),
        ("abs", vec!["p**2 + 1"]),
        ("conjugate", vec!["(x + 1)*exp(y)"]),
        ("real_part", vec!["r + I*p"]),
        ("sign", vec!["-3*x"]),
        ("error_function", vec!["-x"]),
        ("legendre", vec!["x", "0"]),
        ("legendre", vec!["1/x", "0"]),
        ("legendre", vec!["x + 1", "3"]),
        ("polylog", vec!["0", "x + 1"]),
        ("cos", vec![&*format!("-({long})")]),
        ("conjugate", vec![&*long]),
        ("legendre", vec![&*long, "0"]),
    ] {
        let id = ctx
            .registry()
            .function(function)
            .ok_or_else(|| Error::new(ErrorKind::Internal, format!("no {function}")))?;
        let given = arguments
            .iter()
            .map(|text| parse(text))
            .collect::<Result<Vec<_>, _>>()?;
        let count = if arguments[0].len() > 100 { 50 } else { 2000 };
        let cost = measure(count, || ctx.construct(id, &given).unwrap());
        let shown = arguments.join(", ");
        let shown = if shown.len() > 40 {
            "200 terms"
        } else {
            &shown
        };
        rows.push((format!("changed  {function}({shown})"), cost));
    }
    let x = parse("x")?;
    let reciprocal = parse("1/x")?;
    rows.push((
        "changed  x·x⁻¹".into(),
        measure(2000, || ctx.multiply(x, reciprocal).unwrap()),
    ));
    let sum = parse(&long)?;
    rows.push((
        "changed  200 terms + 1 term".into(),
        measure(200, || ctx.add(sum, x).unwrap()),
    ));
    Ok(rows)
}

/// First constructions of distinct calls: the rule runs once and keeps them.
fn kept(ctx: &Ctx<'_>) -> Result<Vec<(String, u64)>, Error> {
    let x = ctx.symbol("x", SymbolOptions::default())?;
    let number = |k: i64| ctx.integer(Integer::from_i64(k));
    let count = 2000;
    let arguments = (1..=count)
        .map(|k| ctx.add(x, number(k)?))
        .collect::<Result<Vec<_>, _>>()?;
    let mut rows = Vec::new();
    for name in ["sin", "exp", "log", "abs", "error_function", "gamma"] {
        let id = ctx.registry().function(name).unwrap();
        ctx.construct(id, &[x])?;
        let before = instructions();
        for &argument in &arguments {
            black_box(ctx.construct(id, &[argument])?);
        }
        let cost = (instructions() - before) / count as u64;
        rows.push((format!("kept     {name}(x + k)"), cost));
    }
    for (name, build) in [
        (
            "power",
            (|ctx, a, _| ctx.power(a, ctx.integer(Integer::from_i64(-2))?))
                as fn(&Ctx<'_>, Expr, Expr) -> Result<Expr, Error>,
        ),
        ("multiply", |ctx, a, x| ctx.multiply(a, x)),
        ("add", |ctx, a, x| ctx.add(a, x)),
    ] {
        let before = instructions();
        for &argument in &arguments {
            black_box(build(ctx, argument, x)?);
        }
        let cost = (instructions() - before) / count as u64;
        rows.push((format!("kept     {name}, distinct"), cost));
    }
    Ok(rows)
}

fn main() {
    verin_test_counters::load_executable_pages();
    let mut best: Vec<(String, u64)> = Vec::new();
    for _ in 0..7 {
        let mut rows = Vec::new();
        for part in [changed, kept] {
            let workspace = Workspace::new(verin::registry());
            let part = workspace
                .run(Arc::new(Settings::default()), &Run::unlimited(), part)
                .expect("the cases construct");
            rows.extend(part);
        }
        if best.is_empty() {
            best = rows;
        } else {
            for (best, row) in best.iter_mut().zip(rows) {
                best.1 = best.1.min(row.1);
            }
        }
    }
    for (name, cost) in best {
        println!("{cost:>10}  {name}");
    }
}
