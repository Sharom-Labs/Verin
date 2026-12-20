//! Compare the Rust and C contracts on the same exact integration inputs.

use std::mem::MaybeUninit;
use std::ptr::{null, null_mut};
use std::sync::Arc;

use verin::{
    Ctx, Error, Expr, IntegrateMethod, IntegrateOptions, IntegrationOperations, LazyCalls,
    ParsingOperations, RewritingOperations, Run, Settings, SymbolOptions, Value, Workspace,
};
use verin_c::*;

use crate::support::Session;

const SOURCE: &str = "(r^2 - 1)/(r - 1)";
const PRIMITIVE: &str = "r^2/2 + r  (r ≠ 1)";

fn rust_context(test: impl FnOnce(&Ctx<'_>, Expr) -> Result<(), Error>) {
    let workspace = Workspace::new(verin::registry());
    workspace
        .run(Arc::new(Settings::default()), &Run::unlimited(), |ctx| {
            let domain = ctx.parse("Reals", Default::default())?;
            let r = ctx.symbol(
                "r",
                SymbolOptions {
                    domain: Some(domain),
                    ..Default::default()
                },
            )?;
            test(ctx, r)
        })
        .unwrap();
}

fn real_coordinate(session: &Session) -> u64 {
    let domain = session.parse("Reals");
    unsafe {
        let mut options = MaybeUninit::uninit();
        verin_symbol_options_init(options.as_mut_ptr());
        let mut options = options.assume_init();
        options.domain = domain;
        let mut r = 0;
        assert_eq!(
            verin_symbol(session.ctx, c"r".as_ptr(), 1, &options, &mut r),
            OK
        );
        r
    }
}

#[test]
fn integration_surfaces_observe_lazy_guard() {
    let session = Session::new();
    rust_context(|ctx, r| {
        let source = ctx.parse(SOURCE, Default::default())?;
        let operand = ctx.lazy().cancel(source, Default::default())?;
        let result = ctx.integrate(
            operand,
            r,
            IntegrateOptions {
                method: IntegrateMethod::Hermite,
                ..Default::default()
            },
        )?;
        assert!(ctx.is_complete(result, Default::default())?);
        assert_eq!(result, ctx.parse(PRIMITIVE, Default::default())?);
        Ok(())
    });
    let r = real_coordinate(&session);
    let source = session.parse(SOURCE);
    unsafe {
        let mut options = MaybeUninit::uninit();
        verin_integrate_options_init(options.as_mut_ptr());
        let mut options = options.assume_init();
        options.method = 3; // VERIN_INTEGRATE_METHOD_HERMITE
        let (mut operand, mut result, mut complete) = (0, 0, false);
        assert_eq!(
            verin_cancel_lazy(session.ctx, source, null(), &mut operand),
            OK
        );
        assert_eq!(
            verin_integrate(session.ctx, operand, r, &options, &mut result),
            OK
        );
        assert_eq!(
            verin_is_complete(session.ctx, result, null(), &mut complete),
            OK
        );
        assert!(complete);
        assert_eq!(result, session.parse(PRIMITIVE));
    }
}

fn check_pending_zero(session: &Session, result: u64) {
    unsafe {
        let mut structure = null_mut();
        assert_eq!(verin_structure(session.ctx, result, &mut structure), OK);
        let text = |value| {
            let mut text = null_mut();
            let mut length = 0;
            assert_eq!(verin_value_text(value, &mut text, &mut length), OK);
            crate::support::take_text(text, length)
        };
        let kind = (0..verin_value_list_length(structure))
            .map(|i| verin_value_list_item(structure, i))
            .find(|&entry| text(verin_value_list_item(entry, 0)) == "kind")
            .map(|entry| text(verin_value_list_item(entry, 1)));
        verin_value_free(structure);
        assert_eq!(kind.as_deref(), Some("pending"));
        let mut answer = 0;
        assert_eq!(verin_evaluate(session.ctx, result, &mut answer), OK);
        assert_eq!(answer, session.integer(0));
    }
}

#[test]
fn integration_surfaces_defer_equal_bounds() {
    let session = Session::new();
    rust_context(|ctx, r| {
        let zero = ctx.parse("0", Default::default())?;
        let result = ctx.integrate(
            r,
            r,
            IntegrateOptions {
                over: Some(Value::List(vec![Value::Expr(zero); 2])),
                ..Default::default()
            },
        )?;
        assert!(ctx.is_deferred(result)?);
        assert_eq!(ctx.force(result)?, zero);
        Ok(())
    });
    let r = real_coordinate(&session);
    unsafe {
        let coordinate = verin_value_new_expression(r);
        let zero = verin_value_new_integer(0);
        let endpoints = [zero.cast_const(); 2];
        let mut bounds = null_mut();
        assert_eq!(
            verin_value_new_list(endpoints.as_ptr(), endpoints.len(), &mut bounds),
            OK
        );
        verin_value_free(zero);

        let mut options = MaybeUninit::uninit();
        verin_integrate_options_init(options.as_mut_ptr());
        let mut options = options.assume_init();
        options.over = bounds;
        let mut typed = 0;
        assert_eq!(verin_integrate(session.ctx, r, r, &options, &mut typed), OK);
        check_pending_zero(&session, typed);

        let mut method = null_mut();
        assert_eq!(verin_value_new_text(c"auto".as_ptr(), 4, &mut method), OK);
        let args = [coordinate, coordinate, method, bounds].map(|p| p.cast_const());
        let mut generic = null_mut();
        assert_eq!(
            verin_operation_call(
                session.ctx,
                c"integrate".as_ptr(),
                9,
                args.as_ptr(),
                args.len(),
                &mut generic
            ),
            OK
        );
        let mut result = 0;
        assert_eq!(verin_value_expression(generic, &mut result), OK);
        check_pending_zero(&session, result);
        for value in [generic, coordinate, method, bounds] {
            verin_value_free(value);
        }
    }
}
