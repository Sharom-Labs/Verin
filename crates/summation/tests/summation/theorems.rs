use verin_summation::field::{ConstantField, Field};
use verin_summation::infinite::hypergeometric::{
    Condition, Series, Theorem, Value, closed_form, ratio_of, series_of, terminating_sum, verify,
};
use verin_summation::infinite::shift_certificate::{shift_relation, verify_shift};
use verin_summation::reading::{Constant, Parameters, Reader};

use crate::support::{constant, parse, with_functions};

fn series(
    read: &dyn Fn(&str) -> verin_summation::field::Fraction<Constant>,
    upper: &[&str],
    lower: &[&str],
    argument: &str,
) -> Series<Constant> {
    Series {
        upper: upper.iter().map(|text| constant(read, text)).collect(),
        lower: lower.iter().map(|text| constant(read, text)).collect(),
        argument: constant(read, argument),
    }
}

const CASES: &[(&[&str], &[&str], &str, Theorem)] = &[
    (&["b", "a"], &["c"], "1", Theorem::Gauss),
    (&["a", "b"], &["1 + a - b"], "-1", Theorem::Kummer),
    (&["a", "b"], &["(a + b + 1)/2"], "1/2", Theorem::GaussSecond),
    (&["a", "1 - a"], &["c"], "1/2", Theorem::Bailey),
    (
        &["c", "a", "b"],
        &["1 + a - b", "1 + a - c"],
        "1",
        Theorem::Dixon,
    ),
    (
        &["a", "c", "b"],
        &["2*c", "(a + b + 1)/2"],
        "1",
        Theorem::Watson,
    ),
    (
        &["1 - a", "c", "a"],
        &["b", "1 + 2*c - b"],
        "1",
        Theorem::Whipple,
    ),
    (
        &["a", "1 + a/2", "b", "c", "d"],
        &["a/2", "1 + a - b", "1 + a - c", "1 + a - d"],
        "1",
        Theorem::Dougall,
    ),
];

fn assert_matched(cases: &[(&[&str], &[&str], &str, Theorem)]) {
    for (upper, lower, argument, theorem) in cases {
        with_functions(&["a", "b", "c", "d"], |f, read| {
            let series = series(read, upper, lower, argument);
            let closed = closed_form(f.constants, &series)?.unwrap();
            assert_eq!(closed.theorem, *theorem);
            assert!(!closed.conditions.is_empty());
            assert!(verify(f.constants, &series, &closed)?);
            // A condition left out is noticed.
            let mut weaker = closed.clone();
            weaker.conditions.pop();
            assert!(!verify(f.constants, &series, &weaker)?);
            Ok(())
        });
    }
}

#[test]
fn symbolic_parameters_are_matched_in_any_order() {
    assert_matched(&CASES[..1]);
}

#[test]
#[ignore = "slow: every order of up to five parameters"]
fn all_theorems_are_matched_in_any_order() {
    assert_matched(CASES);
}

/// Gauss's theorem needs `Re(c-a-b) > 0`: at the border the series
/// diverges, and no value is given.
#[test]
fn hypotheses_are_decided_for_numbers() {
    with_functions(&[], |f, read| {
        let k = f.constants;
        let good = series(read, &["1/2", "1/2"], &["3/2"], "1");
        let closed = closed_form(k, &good)?.unwrap();
        assert_eq!(closed.theorem, Theorem::Gauss);
        assert!(closed.conditions.is_empty());
        let bad = series(read, &["1/2", "1/2"], &["1"], "1");
        assert!(closed_form(k, &bad)?.is_none());
        // (1-z)^(-a) for |z| < 1, and at -1 for Re a < 1
        let bad = series(read, &["3/2"], &[], "-1");
        assert!(closed_form(k, &bad)?.is_none());
        let good = series(read, &["1/2"], &[], "-1");
        assert!(closed_form(k, &good)?.is_some());
        Ok(())
    });
}

/// `₃F₂(-4, 3/10, 6/5; 77/100, 1+a+b-c-n; 1)` by Saalschütz, and by adding.
#[test]
#[ignore = "slow: the theorem for series that end is the last one tried"]
fn a_balanced_series_that_ends() {
    with_functions(&[], |f, read| {
        let k = f.constants;
        let series = series(read, &["-4", "3/10", "6/5"], &["77/100", "-227/100"], "1");
        let closed = closed_form(k, &series)?.unwrap();
        assert_eq!(closed.theorem, Theorem::Saalschuetz);
        let mut value = k.one();
        for (base, count, above) in &closed.value.pochhammers {
            let count = k.integer_value(count).unwrap();
            for step in 0..count {
                let factor = k.add(base, &k.integer(step)?)?;
                let factor = if *above { factor } else { k.inverse(&factor)? };
                value = k.multiply(&value, &factor)?;
            }
        }
        assert_eq!(terminating_sum(k, &series, 100)?, Some(value));
        Ok(())
    });
}

#[test]
fn series_are_read_from_their_quotients() {
    with_functions(&[], |f, read| {
        // C(2n, n)²/32ⁿ: ₂F₁(1/2, 1/2; 1; 1/2)
        let ratio = read("(2*n + 1)^2/(8*(n + 1)^2)");
        let found = series_of(f, &ratio, 0)?.unwrap();
        assert_eq!(found.upper.len(), 2);
        assert_eq!(found.lower.len(), 1);
        assert_eq!(found.argument, constant(read, "1/2"));
        assert_eq!(ratio_of(f, &found)?, ratio);
        assert!(series_of(f, &read("(n^2 + 1)/(n + 1)^2"), 0)?.is_none());
        Ok(())
    });
}

/// Both sides of each theorem satisfy the same recurrence in a parameter,
/// by a telescoping identity.
fn assert_certificates(cases: &[(&[&str], Theorem)]) {
    for (parameters, theorem) in cases {
        with_functions(&["a", "b", "c"], |f, read| {
            let parameters: Vec<Constant> =
                parameters.iter().map(|text| constant(read, text)).collect();
            let Some(mut found) = shift_relation(f, *theorem, &parameters)? else {
                panic!("{theorem:?} has no certificate");
            };
            assert!(verify_shift(f, *theorem, &parameters, &found)?);
            found.factor = f.constants.add(&found.factor, &f.constants.one())?;
            assert!(!verify_shift(f, *theorem, &parameters, &found)?);
            Ok(())
        });
    }
}

#[test]
#[ignore = "slow: each certificate is checked twice"]
fn a_theorem_has_a_certificate_in_a_parameter() {
    assert_certificates(&[(&["a", "1", "3"], Theorem::Gauss)]);
}

/// Symbols cover all values at once; the larger theorems keep one, so that
/// the polynomials stay small.
#[test]
#[ignore = "slow: certificates of eight theorems"]
fn theorems_have_certificates_in_a_parameter() {
    assert_certificates(&[
        (&["a", "b", "c"], Theorem::Gauss),
        (&["a", "b"], Theorem::Kummer),
        (&["a", "b"], Theorem::GaussSecond),
        (&["a", "c"], Theorem::Bailey),
        (&["a", "2/11", "5/13"], Theorem::Dixon),
        (&["a", "2/11", "5/13"], Theorem::Watson),
        (&["a", "2/11", "5/13"], Theorem::Whipple),
        (&["3/7", "2/11", "5/13", "-3/17"], Theorem::Dougall),
    ]);
}

/// For Gauss's theorem the certificate tends to zero exactly under the
/// hypothesis `Re(c-a-b) > 0`.
#[test]
#[ignore = "slow: a certificate with two symbols"]
fn a_certificate_vanishes_at_infinity_under_the_hypothesis() {
    with_functions(&["a", "b", "c"], |f, read| {
        let parameters = ["a", "1/3", "c"].map(|text| constant(read, text));
        let found = shift_relation(f, Theorem::Gauss, &parameters)?.unwrap();
        assert_eq!(found.power, Some(constant(read, "a + 1/3 - c")));
        Ok(())
    });
}

/// The growth of the boundary term is part of what is checked.
#[test]
#[ignore = "slow: finds a certificate first"]
fn a_certificate_with_a_wrong_power_is_refused() {
    with_functions(&["a", "b", "c"], |f, read| {
        let parameters = ["a", "1", "3"].map(|text| constant(read, text));
        let mut found = shift_relation(f, Theorem::Gauss, &parameters)?.unwrap();
        found.power = None;
        assert!(!verify_shift(f, Theorem::Gauss, &parameters, &found)?);
        Ok(())
    });
}

/// `Σ (a)ₙ zⁿ/n!` converges on the circle for `Re a < 1`, except at 1; for
/// `a = 1`, the geometric series, only inside.
#[test]
fn the_binomial_series_keeps_its_exact_disk() {
    with_functions(&["a", "z"], |f, read| {
        let k = f.constants;
        let (a, z) = (constant(read, "a"), constant(read, "z"));
        let general = closed_form(k, &series(read, &["a"], &[], "z"))?.unwrap();
        assert_eq!(
            general.conditions,
            [Condition::InBinomialDisk {
                argument: z.clone(),
                border: k.subtract(&k.one(), &a)?,
            }]
        );
        let geometric = closed_form(k, &series(read, &["1"], &[], "z"))?.unwrap();
        assert_eq!(geometric.conditions, [Condition::InUnitDisk(z)]);
        for (argument, border, expected) in [(-1, 1, true), (-1, 0, false), (1, 1, false)] {
            let condition = Condition::InBinomialDisk {
                argument: k.integer(argument)?,
                border: k.integer(border)?,
            };
            assert_eq!(condition.decide(k)?, Some(expected));
        }
        Ok(())
    });
}

/// `(-a)_a = (-1)^a a!`, where `Γ(-a + a)` would be a pole.
#[test]
fn a_pochhammer_symbol_that_ends_at_a_pole_is_reflected() {
    with_functions(&["a"], |f, read| {
        let k = f.constants;
        let n = parse(k.ctx, "n");
        let found = Parameters {
            expressions: vec![parse(k.ctx, "a")],
        };
        let value = Value {
            scale: k.one(),
            powers: vec![],
            root_of_pi: 0,
            gammas: vec![],
            pochhammers: vec![(constant(read, "-a"), constant(read, "a"), true)],
            exponential: None,
        };
        let written = Reader::new(f, n, &found).series_value(&value)?.unwrap();
        let at = [(parse(k.ctx, "a"), parse(k.ctx, "3"))];
        assert_eq!(
            verin_rewriting::substitute(k.ctx, written, &at)?,
            parse(k.ctx, "-6")
        );
        Ok(())
    });
}
