use verin_summation::field::Field;
use verin_summation::validity::{Validity, cleared, split_content};

use crate::support::{polynomial, with_functions};

#[test]
fn contents_are_split_off() {
    with_functions(&["a", "b"], |f, read| {
        let k = f.constants;
        let p = polynomial(read, "n/(a - 1) + b/(a - 1)");
        let (content, primitive) = split_content(k, &p)?;
        assert_eq!(
            content,
            k.inverse(&read("a - 1").numerator.coefficients()[0])?
        );
        assert_eq!(primitive, polynomial(read, "n + b"));
        // 1/(a n + b) is kept as n/(n + b/a)-like monic data, but a = 0 is
        // no exception.
        let value = read("1/(a*n + b)");
        assert_eq!(cleared(k, &value)?.factor, k.one());
        let mut valid = Validity::default();
        valid.add_fraction(k, &value)?;
        assert!(valid.nonzero.is_empty());
        assert_eq!(valid.without_roots, [polynomial(read, "a*n + b")]);
        Ok(())
    });
}

/// `n + a` from the start on covers `n + a + 2`, in either order.
#[test]
fn shifted_divisors_are_one_condition() {
    with_functions(&["a"], |f, read| {
        for texts in [["n + a", "n + a + 2"], ["n + a + 2", "n + a"]] {
            let mut valid = Validity::default();
            for text in texts {
                valid.add_divisor(f.constants, &polynomial(read, text))?;
            }
            assert_eq!(valid.without_roots, [polynomial(read, "n + a")]);
        }
        Ok(())
    });
}
