use cedar_kernel::*;

use crate::support::*;

#[test]
fn pretty_is_not_implemented_yet() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let error = ctx
            .call_named("to_text", &[Value::Expr(x), Value::Text("pretty".into())])
            .unwrap_err();
        assert!(matches!(error.kind, ErrorKind::InvalidArgument { .. }));
        assert!(
            error.message.contains("not implemented yet"),
            "{}",
            error.message
        );
        Ok(())
    });
}

#[test]
fn a_misspelled_form_raises_with_a_suggestion() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let error = ctx
            .call_named("to_text", &[Value::Expr(x), Value::Text("latx".into())])
            .unwrap_err();
        assert!(
            error.message.contains("did you mean 'latex'?"),
            "{}",
            error.message
        );
        Ok(())
    });
}

#[test]
fn write_text_appends_to_a_string() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let mut out = String::from("e = ");
        cedar_printing::write_text(ctx, x, cedar_printing::Form::OneLine, &mut out)?;
        assert_eq!(out, "e = x");
        Ok(())
    });
}
