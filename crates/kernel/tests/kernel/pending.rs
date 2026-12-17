use std::sync::Arc;

use cedar_kernel::*;

use crate::support::*;

#[test]
#[ignore = "kernel not implemented yet"]
fn facts_of_a_pending_value_never_force_it() {
    with_ctx(|ctx| {
        let x = sym(ctx, "x");
        let facts = Facts { bits: FactBits(FactBits::POSITIVE), ..Facts::default() };
        let spec = PendingSpec {
            operation: ctx.operation("test.double").unwrap(),
            arguments: vec![Value::Expr(x)],
            settings: Arc::clone(ctx.settings()),
            facts,
        };
        let p = ctx.pending(spec)?;
        assert!(matches!(ctx.view(p)?, NodeView::Pending(_)));
        assert!(ctx.facts(p)?.bits.contains(FactBits::POSITIVE));
        assert!(matches!(ctx.view(p)?, NodeView::Pending(_)));
        assert_eq!(ctx.force(p)?, ctx.add(x, x)?);
        Ok(())
    });
}
