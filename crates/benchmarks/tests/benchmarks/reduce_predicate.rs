use verin::*;
use verin_benchmarks::session;

#[path = "../../examples/sweep/real_solution.rs"]
mod real_solution;

#[test]
#[ignore = "slow: starts a full benchmark session"]
fn graph_comparison_keeps_both_the_equation_and_the_parameter_domain() {
    session::execute(|session| {
        let ctx = session.ctx();
        let parse = |text| ctx.parse(text, ParseOptions::default());
        let (x, y, reals) = (parse("x")?, parse("y")?, parse("Reals")?);
        let solution = ctx.force(ctx.solve(
            parse("2*x + 3*y = 5 ∧ x != -1")?,
            &[x, y],
            SolveOptions {
                domain: Some(vec![(x, reals), (y, reals)]),
                ..Default::default()
            },
        )?)?;
        let (predicate, coverage) = session
            .measure(|| real_solution::case_predicate(ctx, solution, &[x, y]))?
            .expect("the free coordinate determines the other coordinate");
        let (yes, no) = (Truth::True, Truth::False);
        assert_eq!(ctx.always(coverage, Default::default())?, yes);
        for (a, b, expected) in [
            ("1", "1", yes),
            ("-4", "13/3", yes),
            ("-1", "7/3", no),
            ("1", "2", no),
        ] {
            let evaluated = ctx.substitute(
                predicate,
                &[(x, parse(a)?), (y, parse(b)?)],
                Default::default(),
            )?;
            assert_eq!(
                ctx.always(evaluated, Default::default())?,
                expected,
                "at ({a}, {b}): {} from {}",
                ctx.to_text(evaluated, Default::default())?,
                ctx.to_text(predicate, Default::default())?
            );
        }
        Ok(String::new())
    })
    .unwrap();
}

#[test]
#[ignore = "slow: starts a full benchmark session"]
fn an_infinite_family_has_no_graph_predicate() {
    session::execute(|session| {
        let ctx = session.ctx();
        let parse = |text| ctx.parse(text, ParseOptions::default());
        let (x, reals) = (parse("x")?, parse("Reals")?);
        let periodic = ctx.force(ctx.solve(
            parse("sin(x) = 0")?,
            &[x],
            SolveOptions {
                domain: Some(vec![(x, reals)]),
                ..Default::default()
            },
        )?)?;
        let predicate = session.measure(|| real_solution::predicate(ctx, periodic, x))?;
        assert!(predicate.is_none());
        Ok(String::new())
    })
    .unwrap();
}
