//! Both approved call forms construct the same head; an omitted a is one.

use verin_kernel::{Construction, Ctx, Error, ErrorKind, Integer, NodeView, RuleOutcome, Value};

fn invalid() -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "arguments".into(),
        },
        "zeta_function takes an expression s and an optional expression a",
    )
}

pub(super) fn operation(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let args = match args {
        [s, Value::Nothing] => std::slice::from_ref(s),
        [_] | [_, _] => args,
        _ => return Err(invalid()),
    };
    super::construct_notation(ctx, "zeta_function", args.len(), args)
}

pub(super) fn construct(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    match c.arguments() {
        [_] => Ok(RuleOutcome::Keep),
        &[s, a] => {
            let ctx = c.ctx();
            if matches!(ctx.view(a)?, NodeView::Integer(n) if *n == Integer::ONE) {
                let head = ctx
                    .registry()
                    .function("zeta_function")
                    .expect("its rule is running");
                return Ok(RuleOutcome::Replace(ctx.construct(head, &[s])?));
            }
            Ok(RuleOutcome::Keep)
        }
        _ => Err(invalid()),
    }
}
