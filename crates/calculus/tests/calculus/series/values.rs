//! The series value: printing, its questions.

use cedar::*;

#[test]
fn scratch_print() {
    crate::support::with_plain_ctx(|ctx| {
        for (text, up_to) in [
            ("exp(x)", "4"),
            ("1/sin(x)", "3"),
            ("tan(x^(2/5) + x^(2/3) + x)", "9/5"),
            ("sin(x + b)", "2"),
            ("x^x", "2"),
        ] {
            let s = super::series(ctx, text, "0", up_to, cedar::SeriesExpansionSide::Right);
            match s {
                Ok(s) => {
                    let t = ctx
                        .without_big_o(s, cedar::WithoutBigOOptions::default())
                        .unwrap();
                    let o = ctx.big_o(s, cedar::BigOOptions::default()).unwrap();
                    println!(
                        "{text}: {} | {} | raw {}",
                        crate::support::text(ctx, t),
                        crate::support::text(ctx, o),
                        crate::support::text(ctx, s)
                    );
                }
                Err(e) => println!("{text}: error {e:?}"),
            }
        }
        assert_eq!(1, 2);
        Ok(())
    });
}
