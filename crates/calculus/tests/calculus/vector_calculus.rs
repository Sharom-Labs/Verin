use crate::engine::*;
use crate::support::{parse, with_ctx};

fn apply(ctx: &Ctx<'_>, name: &str, field: Expr, axes: &[Expr]) -> Result<Expr, Error> {
    let arguments = [
        Value::Expr(field),
        Value::List(axes.iter().copied().map(Value::Expr).collect()),
    ];
    let Value::Expr(result) = ctx.call(ctx.operation(name).unwrap(), &arguments)? else {
        panic!("a calculus operation must return an expression");
    };
    Ok(result)
}

fn mixed_field(ctx: &Ctx<'_>, coefficient: i64) -> Result<([Expr; 3], Expr), Error> {
    let axes = [parse(ctx, "vc_x"), parse(ctx, "vc_y"), parse(ctx, "vc_z")];
    let [x, y, z] = axes;
    let c = ctx.integer(Integer::from_i64(coefficient))?;
    let mixed = ctx.multiply(c, ctx.multiply(x, ctx.multiply(y, z)?)?)?;
    Ok((axes, ctx.add(mixed, ctx.multiply(x, x)?)?))
}

macro_rules! cartesian_identities {
    ($name:ident, $coefficient:expr) => {
        #[test]
        fn $name() {
            with_ctx(|ctx| {
                let (axes, field) = mixed_field(ctx, $coefficient)?;
                let grad = apply(ctx, "gradient", field, &axes)?;
                let zero = parse(ctx, "0");
                assert_eq!(
                    apply(ctx, "curl", grad, &axes)?,
                    parse(ctx, "Vector(0,0,0)")
                );
                let vector = ctx.vector(&[field, axes[0], axes[1]], VectorOptions::default())?;
                let curl = apply(ctx, "curl", vector, &axes)?;
                assert_eq!(apply(ctx, "divergence", curl, &axes)?, zero);
                assert_eq!(
                    apply(ctx, "divergence", grad, &axes)?,
                    apply(ctx, "laplacian", field, &axes)?
                );
                Ok(())
            });
        }
    };
}

cartesian_identities!(cartesian_identities_at_negative_coefficient, -3);
cartesian_identities!(cartesian_identities_at_zero_coefficient, 0);
cartesian_identities!(cartesian_identities_at_positive_coefficient, 7);

#[test]
fn a_vanishing_curl_retains_the_hole_of_the_original_field() {
    with_ctx(|ctx| {
        let axes = [parse(ctx, "vc_hole_x"), parse(ctx, "vc_hole_y")];
        let field = parse(ctx, "vc_hole_x / vc_hole_x");
        let grad = apply(ctx, "gradient", field, &axes)?;
        let curl = apply(ctx, "curl", grad, &axes)?;
        assert_eq!(
            curl,
            ctx.guarded(parse(ctx, "0"), &[parse(ctx, "vc_hole_x != 0")])?
        );
        Ok(())
    });
}
