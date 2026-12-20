use verin_kernel::*;

use crate::support::*;

#[test]
fn pretty_stacks_fractions() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let e = divide(ctx, x, integer(ctx, 2));
        let options = verin_api::ToTextOptions {
            form: Some(verin_api::ToTextForm::Pretty),
            ..Default::default()
        };
        use verin_api::PrintingOperations;
        assert_eq!(ctx.to_text(e, options)?, "x\n─\n2");
        let ascii = verin_api::ToTextOptions {
            form: Some(verin_api::ToTextForm::PrettyAscii),
            ..Default::default()
        };
        assert_eq!(ctx.to_text(e, ascii)?, "x\n-\n2");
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
        verin_printing::write_text(ctx, x, verin_printing::Form::OneLine, &mut out)?;
        assert_eq!(out, "e = x");
        Ok(())
    });
}
