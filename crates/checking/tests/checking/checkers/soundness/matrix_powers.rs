//! The check of a matrix power multiplies the matrix out, so it must
//! decline an exponent too large for that instead of running on.

use verin_kernel::*;

use super::{call, checked, tuple};
use crate::support::*;

#[test]
fn a_huge_exponent_is_declined() {
    with_ctx(|ctx| {
        let (zero, one) = (int(ctx, 0), int(ctx, 1));
        let rows = [tuple(ctx, &[one, zero]), tuple(ctx, &[zero, one])];
        let identity = call(ctx, "matrix", &rows);
        let level = |exponent| {
            checked(
                ctx,
                "matrix_power",
                &[
                    Value::Expr(identity),
                    Value::Integer(Integer::from_i64(exponent)),
                ],
                Value::Expr(identity),
            )
        };
        assert_eq!(level(-3)?, EvidenceLevel::VerinProved);
        for exponent in [1_000_000_000_000_000, i64::MIN] {
            assert_eq!(level(exponent)?, EvidenceLevel::Unsupported);
        }
        Ok(())
    });
}
