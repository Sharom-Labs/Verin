use verin_summation::infinite::rational::{
    RationalSum, alternating_rational_sum, partial_fractions, rational_sum, recombine,
};

use crate::support::with_functions;

#[test]
fn partial_fractions_add_up_again() {
    with_functions(&["a"], |f, read| {
        for text in [
            "1/(n^2 + 1)",
            "(3*n + 2)/((n^2 + n + 1)^2*(n - 5)^3)",
            "1/(n^3 - 2)",
            "n/((n + a)*(n^2 - a))",
        ] {
            let value = read(text);
            let parts = partial_fractions(f, &value)?;
            assert_eq!(recombine(f, &parts)?, value, "{text}");
        }
        Ok(())
    });
}

#[test]
fn convergence_and_poles_are_decided_first() {
    with_functions(&[], |f, read| {
        assert_eq!(rational_sum(f, &read("1/n"), 1)?, RationalSum::Divergent);
        assert_eq!(
            rational_sum(f, &read("n/(n^2 + 1)"), 1)?,
            RationalSum::Divergent
        );
        assert_eq!(
            rational_sum(f, &read("1/(n - 3)^2"), 1)?,
            RationalSum::Undefined { index: 3 }
        );
        assert!(matches!(
            rational_sum(f, &read("1/(n - 3)^2"), 4)?,
            RationalSum::Value(_)
        ));
        // The terms of Σ (-1)ⁿ n/(n+1) do not tend to zero.
        assert_eq!(
            alternating_rational_sum(f, &read("n/(n + 1)"), 0)?,
            RationalSum::Divergent
        );
        Ok(())
    });
}

/// `Σ (-1)ⁿ/(n+1)` is `Σ 1/((2m+1)(2m+2))`.
#[test]
fn alternating_sums_are_paired() {
    with_functions(&[], |f, read| {
        let RationalSum::Value(sum) = alternating_rational_sum(f, &read("1/(n + 1)"), 0)? else {
            panic!("no value");
        };
        assert_eq!(recombine(f, &sum.parts)?, read("1/((2*n + 1)*(2*n + 2))"));
        Ok(())
    });
}
