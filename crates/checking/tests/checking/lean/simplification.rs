//! End-to-end replay of recorded simplifications, and mutations checked by
//! Lean itself rather than by Cedar's numerical checker.

use cedar_checking::{lean::*, rewrite_chain, rewrite_chain_steps};
use cedar_kernel::*;
use cedar_lean::Verdict;

use super::{certified, lean_project};
use crate::support::*;

fn unary(ctx: &Ctx<'_>, name: &str, value: Expr) -> Result<Expr, Error> {
    ctx.construct(ctx.registry().function(name).unwrap(), &[value])
}

fn cases(ctx: &Ctx<'_>) -> Result<Vec<(&'static str, Expr, Expr)>, Error> {
    let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
    let p = member(ctx, "p", "PositiveReals");
    let t = member(ctx, "t", "Reals");
    let (one, two, three) = (int(ctx, 1), int(ctx, 2), int(ctx, 3));
    let (sin, cos) = (unary(ctx, "sin", x)?, unary(ctx, "cos", x)?);
    let square = |e| ctx.power(e, two);
    let negative = |e| ctx.multiply(int(ctx, -1), e);
    let double = |e| ctx.multiply(two, e);
    let sum = ctx.add(square(sin)?, square(cos)?)?;
    let exp_log = unary(ctx, "exp", double(unary(ctx, "log", x)?)?)?;
    let guard = relation(ctx, BuiltinFunction::NotEqual, x, int(ctx, 0));
    let (sinh, cosh) = (unary(ctx, "sinh", t)?, unary(ctx, "cosh", t)?);
    Ok(vec![
        (
            "Pythagorean",
            ctx.add(
                ctx.multiply(three, square(sin)?)?,
                ctx.add(ctx.multiply(three, square(cos)?)?, y)?,
            )?,
            ctx.add(three, y)?,
        ),
        (
            "cosine double angle",
            ctx.add(square(cos)?, negative(square(sin)?)?)?,
            unary(ctx, "cos", double(x)?)?,
        ),
        (
            "sine double angle",
            double(ctx.multiply(sin, cos)?)?,
            unary(ctx, "sin", double(x)?)?,
        ),
        (
            "tangent",
            ctx.multiply(sin, ctx.power(cos, int(ctx, -1))?)?,
            unary(ctx, "tan", x)?,
        ),
        (
            "exponentials",
            ctx.multiply(unary(ctx, "exp", x)?, unary(ctx, "exp", y)?)?,
            unary(ctx, "exp", ctx.add(x, y)?)?,
        ),
        (
            "positive log factor",
            ctx.add(unary(ctx, "log", p)?, unary(ctx, "log", y)?)?,
            unary(ctx, "log", ctx.multiply(p, y)?)?,
        ),
        (
            "exp log with hole",
            exp_log,
            ctx.guarded(square(x)?, &[guard])?,
        ),
        (
            "real square root",
            ctx.power(square(t)?, fraction(ctx, 1, 2))?,
            unary(ctx, "abs", t)?,
        ),
        (
            "real hyperbolic",
            ctx.add(square(cosh)?, negative(square(sinh)?)?)?,
            one,
        ),
        (
            "real trig",
            ctx.add(
                square(unary(ctx, "sin", t)?)?,
                square(unary(ctx, "cos", t)?)?,
            )?,
            one,
        ),
        (
            "real tangent",
            ctx.multiply(
                unary(ctx, "sin", t)?,
                ctx.power(unary(ctx, "cos", t)?, int(ctx, -1))?,
            )?,
            unary(ctx, "tan", t)?,
        ),
        (
            "real exponentials",
            ctx.multiply(unary(ctx, "exp", t)?, unary(ctx, "exp", p)?)?,
            unary(ctx, "exp", ctx.add(p, t)?)?,
        ),
        (
            "positive root product",
            ctx.multiply(
                ctx.power(p, fraction(ctx, 1, 2))?,
                ctx.power(member(ctx, "q", "PositiveReals"), fraction(ctx, 1, 2))?,
            )?,
            ctx.power(
                ctx.multiply(p, member(ctx, "q", "PositiveReals"))?,
                fraction(ctx, 1, 2),
            )?,
        ),
        (
            "guarded input",
            ctx.guarded(
                sum,
                &[relation(ctx, BuiltinFunction::NotEqual, y, int(ctx, 0))],
            )?,
            ctx.guarded(
                one,
                &[relation(ctx, BuiltinFunction::NotEqual, y, int(ctx, 0))],
            )?,
        ),
        ("complex sum", sum, one),
    ])
}

#[test]
#[ignore = "slow: runs Lean"]
fn elementary_simplifications_reach_lean_certified() {
    let project = lean_project();
    with_ctx(|ctx| {
        let mut names = Vec::new();
        let mut certificates = Vec::new();
        for (name, input, expected) in cases(ctx)? {
            assert_eq!(simplify(ctx, input)?, expected, "{name}");
            let certificate = certified(ctx, input, simplify)?;
            let steps = rewrite_chain_steps(ctx, &certificate)?;
            assert!(
                steps.iter().any(|step| step
                    .theorems
                    .iter()
                    .any(|theorem| theorem.0.starts_with("Cedar.Rules.simplify"))),
                "{name}"
            );
            names.push(name);
            certificates.push(certificate);
        }
        let replay = lean_certify(ctx, &certificates, &project, None)?;
        let failures: Vec<_> = names
            .iter()
            .zip(&replay.reasons)
            .filter(|(_, reason)| reason.is_some())
            .collect();
        if !failures.is_empty() {
            for (index, reason) in replay.reasons.iter().enumerate() {
                if reason.is_some() {
                    eprintln!(
                        "{}:\n{}",
                        names[index],
                        to_lean(ctx, &certificates[index], "example")?
                    );
                }
            }
        }
        assert!(failures.is_empty(), "{failures:#?}");
        assert_eq!(
            replay.levels,
            vec![EvidenceLevel::LeanCertified; names.len()]
        );
        Ok(())
    });
}

#[test]
#[ignore = "slow: runs Lean"]
fn lean_rejects_a_wrong_step_and_a_dropped_log_guard() {
    let project = lean_project();
    let claims = with_ctx(|ctx| {
        let find = |key| {
            cases(ctx)
                .unwrap()
                .into_iter()
                .find(|(name, _, _)| *name == key)
                .unwrap()
        };
        let (_, input, _) = find("sine double angle");
        let honest = certified(ctx, input, simplify)?;
        let mut steps = rewrite_chain_steps(ctx, &honest)?;
        steps[0].output = int(ctx, 13);
        let mut wrong_step = rewrite_chain(ctx, honest.claim, &steps)?;
        wrong_step.payload.insert(0, honest.payload[0]);
        let (_, input, result) = find("exp log with hole");
        let mut missing_guard = certified(ctx, input, simplify)?;
        let NodeView::Guarded { value, .. } = ctx.view(result)? else {
            panic!("expected a guarded result");
        };
        missing_guard.claim = relation(ctx, BuiltinFunction::Equal, input, value);
        let no_guards = ctx.construct_builtin(BuiltinFunction::Tuple, &[])?;
        missing_guard.payload[0] = ctx.construct_builtin(
            BuiltinFunction::Tuple,
            &[input, value, no_guards, no_guards],
        )?;
        Ok(vec![
            lean_claim(ctx, &honest)?,
            lean_claim(ctx, &wrong_step)?,
            lean_claim(ctx, &missing_guard)?,
        ])
    });
    let checked = cedar_lean::check(&project, &claims, None).unwrap();
    assert_eq!(checked.verdicts[0], Verdict::Accepted);
    for verdict in &checked.verdicts[1..] {
        assert!(
            matches!(verdict, Verdict::Rejected(reason) if reason.contains("unsolved goals") || reason.contains("failed") || reason.contains("made no progress")),
            "{verdict:?}"
        );
    }
}
