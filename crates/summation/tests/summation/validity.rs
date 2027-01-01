use verin_summation::field::Field;
use verin_summation::validity::{Validity, cleared, split_content};

use crate::support::{constant, polynomial, with_functions};

#[test]
fn contents_are_split_off() {
    with_functions(&["a", "b"], |f, read| {
        let k = f.constants;
        let p = polynomial(read, "n/(a - 1) + b/(a - 1)");
        let (content, primitive) = split_content(k, &p)?;
        assert_eq!(content, k.inverse(&constant(read, "a - 1"))?);
        assert_eq!(primitive, polynomial(read, "n + b"));
        // 1/(a n + b) is kept as (1/a)/(n + b/a), but a = 0 is no exception.
        let value = read("1/(a*n + b)");
        assert_eq!(cleared(k, &value)?.factor, k.one());
        let mut valid = Validity::default();
        valid.add_fraction(k, &value)?;
        assert!(valid.nonzero.is_empty());
        assert_eq!(valid.without_roots, [polynomial(read, "a*n + b")]);
        Ok(())
    });
}

/// `a/(a n + a)` is `1/(n + 1)` only for `a ≠ 0`.
#[test]
fn a_written_divisor_keeps_its_factor() {
    with_functions(&["a"], |f, read| {
        let k = f.constants;
        let mut valid = Validity::default();
        valid.add_written_divisor(k, &polynomial(read, "a*n + a"))?;
        assert_eq!(valid.nonzero, [constant(read, "a").numerator]);
        assert!(valid.without_roots.is_empty());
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

/// `a + 1` is the value of `n + a` at 1; `a - 1` is none from there on.
#[test]
fn implied_conditions_are_dropped() {
    with_functions(&["a"], |f, read| {
        let k = f.constants;
        let mut valid = Validity::default();
        valid.add_divisor(k, &polynomial(read, "n + a"))?;
        for text in ["a + 1", "a - 1"] {
            valid.add_nonzero(k, &constant(read, text).numerator)?;
        }
        let valid = valid.without_implied(k, 1)?;
        assert_eq!(valid.nonzero, [constant(read, "a - 1").numerator]);
        Ok(())
    });
}
