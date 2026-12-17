//! The unevaluated limit: what no method decides, incomplete, printed and
//! parsed back; invalid input raises.

use cedar::*;

use super::limit_in;
use crate::support::{parse, text, with_ctx};

#[test]
#[ignore = "slow: an undecided limit tries every method, about 1.3 ms"]
fn an_undecided_limit_is_incomplete_and_round_trips() {
    with_ctx(|ctx| {
        // A complex rate: the case split covers real parameters only.
        let result = limit_in(ctx, "exp(a*x)", "infinity", LimitSide::Both)?;
        let printed = text(ctx, result);
        assert_eq!(printed, "limit(exp(a·x), x, ∞)");
        let right = limit_in(ctx, "(3**x + 5**x)**(1/x)", "0", LimitSide::Right)?;
        assert_eq!(parse(ctx, &text(ctx, right)), right);
        assert_eq!(parse(ctx, &printed), result);
        assert!(!ctx.is_complete(result, IsCompleteOptions::default())?);
        Ok(())
    });
}

#[test]
#[ignore = "slow: an undecided limit tries every method, about 1.2 ms"]
fn a_one_sided_unevaluated_limit_round_trips() {
    with_ctx(|ctx| {
        let right = limit_in(ctx, "(3**x + 5**x)**(1/x)", "0", LimitSide::Right)?;
        assert_eq!(parse(ctx, &text(ctx, right)), right);
        Ok(())
    });
}

#[test]
fn a_proved_nonexistence_is_complete_and_round_trips() {
    with_ctx(|ctx| {
        let result = limit_in(ctx, "sin(x)", "infinity", LimitSide::Both)?;
        let printed = text(ctx, result);
        assert_eq!(parse(ctx, &printed), result);
        assert!(ctx.is_complete(result, IsCompleteOptions::default())?);
        Ok(())
    });
}

#[test]
fn invalid_input_raises() {
    with_ctx(|ctx| {
        let e = parse(ctx, "x");
        let x = parse(ctx, "x");
        let missing = ctx.limit(e, x, LimitOptions::default());
        assert!(matches!(
            missing,
            Err(Error {
                kind: ErrorKind::InvalidArgument { .. },
                ..
            })
        ));
        let sided = limit_in(ctx, "x", "infinity", LimitSide::Left);
        assert!(matches!(
            sided,
            Err(Error {
                kind: ErrorKind::InvalidArgument { .. },
                ..
            })
        ));
        let not_symbol = ctx.limit(
            e,
            parse(ctx, "x + 1"),
            LimitOptions {
                to: Some(parse(ctx, "0")),
                side: LimitSide::Both,
            },
        );
        assert!(matches!(
            not_symbol,
            Err(Error {
                kind: ErrorKind::InvalidArgument { .. },
                ..
            })
        ));
        Ok(())
    });
}

#[test]
fn the_checker_accepts_unevaluated_limits_and_does_not_judge_decided_ones() {
    with_ctx(|ctx| {
        let checkers = ctx.registry().checkers(ctx.operation("limit").unwrap());
        assert_eq!(checkers.len(), 1);
        let inputs = [
            Value::Expr(parse(ctx, "sin(x)/x")),
            Value::Expr(parse(ctx, "x")),
            Value::Expr(parse(ctx, "0")),
            Value::Text("both".into()),
        ];
        let unevaluated = parse(ctx, "limit(sin(x)/x, x, 0)");
        let level = checkers[0](ctx, &inputs, &Value::Expr(unevaluated))?;
        assert_eq!(level, EvidenceLevel::CedarProved);
        let level = checkers[0](ctx, &inputs, &Value::Expr(parse(ctx, "1")))?;
        assert_eq!(level, EvidenceLevel::Unsupported);
        Ok(())
    });
}
