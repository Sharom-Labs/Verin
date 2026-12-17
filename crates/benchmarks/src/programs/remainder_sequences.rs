//! SymPy's `benchmarks/polys.py`: `prem(f, g, x)` and
//! `subresultants(f, g, x)` of the gcd examples. The `dense` and `sparse`
//! variants measure SymPy's `Poly` and polynomial ring representations;
//! Cedar has no polynomial type at the expression level, so all three run
//! the same operation on expressions.

use cedar::*;

use super::examples::{
    Example, linear_dense_quadratic, quadratic_non_monic, sparse_high_degree,
    sparse_non_monic_quadratic,
};
use super::{symbol, text};
use crate::session::Session;

type Build = fn(&Ctx<'_>, usize) -> Result<Example, Error>;

fn pseudo_remainder(session: &Session<'_, '_>, build: Build, n: usize) -> Result<String, Error> {
    let ctx = session.ctx();
    let (f, g) = build(ctx, n)?;
    let x = symbol(ctx, "x")?;
    let result =
        session.measure(|| ctx.pseudo_remainder(f, g, x, PseudoRemainderOptions::default()))?;
    text(ctx, result)
}

fn subresultants(session: &Session<'_, '_>, build: Build, n: usize) -> Result<String, Error> {
    let ctx = session.ctx();
    let (f, g) = build(ctx, n)?;
    let x = symbol(ctx, "x")?;
    let sequence =
        session.measure(|| ctx.subresultants(f, g, x, SubresultantsOptions::default()))?;
    let printed = sequence
        .into_iter()
        .map(|e| text(ctx, e))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(printed.join("; "))
}

macro_rules! programs {
    ($($name:ident: $operation:ident, $build:ident($n:expr);)*) => {
        $(
            pub fn $name(session: &Session<'_, '_>) -> Result<String, Error> {
                $operation(session, $build, $n)
            }
        )*
    };
}

programs! {
    pseudo_remainder_linear_dense_1: pseudo_remainder, linear_dense_quadratic(1);
    pseudo_remainder_linear_dense_3: pseudo_remainder, linear_dense_quadratic(3);
    pseudo_remainder_linear_dense_5: pseudo_remainder, linear_dense_quadratic(5);
    pseudo_remainder_quadratic_non_monic_1: pseudo_remainder, quadratic_non_monic(1);
    pseudo_remainder_quadratic_non_monic_3: pseudo_remainder, quadratic_non_monic(3);
    pseudo_remainder_quadratic_non_monic_5: pseudo_remainder, quadratic_non_monic(5);
    subresultants_linear_dense_1: subresultants, linear_dense_quadratic(1);
    subresultants_linear_dense_2: subresultants, linear_dense_quadratic(2);
    subresultants_linear_dense_3: subresultants, linear_dense_quadratic(3);
    subresultants_sparse_high_degree_1: subresultants, sparse_high_degree(1);
    subresultants_sparse_high_degree_3: subresultants, sparse_high_degree(3);
    subresultants_sparse_high_degree_5: subresultants, sparse_high_degree(5);
    subresultants_quadratic_non_monic_1: subresultants, quadratic_non_monic(1);
    subresultants_quadratic_non_monic_2: subresultants, quadratic_non_monic(2);
    subresultants_quadratic_non_monic_3: subresultants, quadratic_non_monic(3);
    subresultants_sparse_non_monic_1: subresultants, sparse_non_monic_quadratic(1);
    subresultants_sparse_non_monic_3: subresultants, sparse_non_monic_quadratic(3);
    subresultants_sparse_non_monic_5: subresultants, sparse_non_monic_quadratic(5);
}
