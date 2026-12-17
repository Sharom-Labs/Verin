use crate::support::*;

#[test]
fn explore() {
    for (input, op) in [
        (
            "(x+1)**3",
            expand
                as for<'a, 'b> fn(
                    &'a cedar_kernel::Ctx<'b>,
                    cedar_kernel::Expr,
                )
                    -> Result<cedar_kernel::Expr, cedar_kernel::Error>,
        ),
        ("(x+y+1)**2", expand),
        ("x*(1/x + 1)", expand),
        ("sin(x*(x+1))", expand),
        ("(x+1)**-2", expand),
        ("(x**(1/2)+1)**2", expand),
        ("x**2-1", factor),
        ("2*x**2-2", factor),
        ("x**2/2-1/2", factor),
        ("(x**2-1)/(x+1)", factor),
        ("x**2*y - y", factor),
        ("x**2-y**2", factor),
        ("(x**2-1)/(x-1)", cancel),
        ("(x**2-1)/(x**2-2*x+1)", cancel),
        ("1/(1/(x+1)+1)", cancel),
        ("(x/2+1/2)/(x/3)", cancel),
        ("1/x+1/y", together),
        ("1/x+1/x**2", together),
        ("x/2+1/3", together),
        ("1/(1/(x+1)+1)", together),
    ] {
        let out = with_plain_ctx(|ctx| {
            let e = parse(ctx, input);
            Ok(match op(ctx, e) {
                Ok(r) => text(ctx, r),
                Err(err) => format!("ERROR {err:?}"),
            })
        });
        println!("{input}  =>  {out}");
    }
    let out = with_plain_ctx(|ctx| {
        let a = parse(ctx, "2*x+2");
        let b = parse(ctx, "4*x**2-4");
        let c = parse(ctx, "x**2*y+x*y");
        let d = parse(ctx, "x*y**2+y**2");
        Ok(format!(
            "{} | {}",
            text(ctx, gcd(ctx, a, b)?),
            text(ctx, gcd(ctx, c, d)?)
        ))
    });
    println!("gcd => {out}");
}
