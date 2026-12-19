use verin::*;
use verin_benchmarks::{antiderivative, session};

#[test]
#[ignore = "slow: independent numerical checker samples guarded primitives"]
fn comparison_checks_the_derivative_not_the_form_of_the_primitive() {
    session::execute(|session| {
        let ctx = session.ctx();
        let parse = |text| ctx.parse(text, ParseOptions::default());
        let x = parse("x")?;
        let f = parse("log(x)*x^(4/3)")?;
        let primitive =
            session.measure(|| ctx.force(ctx.integrate(f, x, Default::default())?))?;
        let shifted = ctx.add(primitive, parse("17")?)?;
        assert!(antiderivative::agrees(ctx, f, x, primitive)?);
        assert!(antiderivative::agrees(ctx, f, x, shifted)?);
        assert!(!antiderivative::agrees(ctx, f, x, ctx.add(primitive, x)?)?);
        Ok(String::new())
    })
    .unwrap();
}
