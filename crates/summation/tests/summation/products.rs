use verin_summation::product::{InfiniteProduct, finite_product, infinite_product, verify};

use crate::support::{constant, with_functions};

#[test]
fn finite_products_know_their_zeros_and_poles() {
    with_functions(&[], |f, read| {
        // Π (j-3)/(j-5) from 1: zero from n = 4 on, undefined from n = 6.
        let value = read("(n - 3)/(n - 5)");
        let found = finite_product(f, &value, &[], 1)?;
        assert_eq!(found.zero_at, Some(3));
        assert_eq!(found.undefined_at, Some(5));
        assert_eq!(found.valid_to, Some(3));
        assert!(verify(f, &value, &found.value)?);
        // A canceled pole still counts.
        let found = finite_product(f, &read("n + 1"), &[2], 0)?;
        assert_eq!(found.undefined_at, Some(2));
        let found = finite_product(f, &read("n^2 + 1"), &[], 0)?;
        assert_eq!(found.valid_to, None);
        Ok(())
    });
}

#[test]
fn a_wrong_product_is_refused() {
    with_functions(&[], |f, read| {
        let value = read("(n + 1)/(n + 2)^2");
        let mut found = finite_product(f, &value, &[], 0)?.value;
        assert!(verify(f, &value, &found)?);
        found.factors[0].1 += 1;
        assert!(!verify(f, &value, &found)?);
        Ok(())
    });
}

fn assert_products(cases: &[(&str, i64, &str)]) {
    with_functions(&[], |f, read| {
        for (factor, from, expected) in cases {
            let found = infinite_product(f, &read(factor), &[], *from)?;
            let kind = match found {
                InfiniteProduct::Value(_) => "value",
                InfiniteProduct::Zero => "zero",
                InfiniteProduct::Infinite { sign: 1 } => "infinite",
                InfiniteProduct::Infinite { sign: -1 } => "minus",
                InfiniteProduct::Infinite { .. } => "both",
                InfiniteProduct::Alternating(_) => "alternating",
                InfiniteProduct::Undefined { .. } => "undefined",
                InfiniteProduct::Undecided => "undecided",
            };
            assert_eq!(kind, *expected, "{factor}");
        }
        Ok(())
    });
}

#[test]
fn infinite_products_have_their_limits() {
    assert_products(&[
        // ~ 1/n, ~ n, and 1/n!
        ("n/(n + 1)", 1, "zero"),
        ("(n + 1)/n", 1, "infinite"),
        ("1/(n + 1)", 0, "zero"),
    ]);
}

#[test]
fn products_without_a_limit_say_why() {
    assert_products(&[
        ("-(n + 1)/n", 1, "both"),
        ("-1", 0, "alternating"),
        ("1/(n - 4)", 1, "undefined"),
        // One negative factor: (1-4)/(1+1) …
        ("(n - 3/2)/(n + 1)*(n + 9)/n", 1, "minus"),
    ]);
}

/// 1/2, and sinh(π)/π.
#[test]
fn infinite_products_have_values() {
    assert_products(&[
        ("1 - 1/n^2", 2, "value"),
        ("1 + 1/n^2", 1, "value"),
        ("1 - 1/n^2", 1, "zero"),
    ]);
}

/// Wallis: `Π 4n²/(4n²-1) = Γ(1/2) Γ(3/2)/Γ(1)² = π/2`.
#[test]
fn a_value_lists_its_gamma_functions() {
    with_functions(&[], |f, read| {
        let InfiniteProduct::Value(value) =
            infinite_product(f, &read("4*n^2/(4*n^2 - 1)"), &[], 1)?
        else {
            panic!("no value");
        };
        assert_eq!(value.scale, constant(read, "1"));
        let mut exponents: Vec<i64> = value.factors.iter().map(|(_, e)| *e).collect();
        exponents.sort_unstable();
        assert_eq!(exponents, [-1, -1, 2]);
        Ok(())
    });
}
