use verin::*;

use crate::support::{integer, with_ctx};

#[test]
fn world_vector_products_and_norm_are_exact() {
    with_ctx(|ctx| {
        let zero = integer(ctx, 0)?;
        let two = integer(ctx, 2)?;
        let three = integer(ctx, 3)?;
        let world = ctx.frame_world(Default::default())?;
        let u = ctx.vector(
            &[two, zero, zero],
            VectorOptions {
                frame: Some(world),
                ..Default::default()
            },
        )?;
        let v = ctx.vector(&[zero, three, zero], Default::default())?;
        let cross = ctx.vector_cross(u, v, Default::default())?;
        assert_eq!(ctx.vector_dot(u, cross, Default::default())?, zero);
        assert_eq!(ctx.vector_dot(v, cross, Default::default())?, zero);
        assert_eq!(
            ctx.vector_components(cross, Default::default())?,
            [zero, zero, integer(ctx, 6)?]
        );
        assert_eq!(
            ctx.vector_norm(cross, Default::default())?,
            integer(ctx, 6)?
        );
        Ok(())
    });
}
