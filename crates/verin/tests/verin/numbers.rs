use verin::*;

use crate::support::with_ctx;

#[test]
fn decimal_literals_keep_digits_beyond_binary_float_precision() {
    with_ctx(|ctx| {
        let literal = ctx.exact("-0.1000000000000000000001", ExactOptions::default())?;
        let ratio = ctx.parse(
            "-1000000000000000000001/10000000000000000000000",
            ParseOptions::default(),
        )?;
        assert_eq!(literal, ratio);
        assert_ne!(literal, ctx.exact("-0.1", ExactOptions::default())?);
        Ok(())
    });
}
