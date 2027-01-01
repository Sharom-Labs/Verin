use verin_summation::Limit;
use verin_summation::field::{Field, Fraction, FunctionField};
use verin_summation::polynomial::evaluate;
use verin_summation::q_series::Base;
use verin_summation::q_series::creative::{
    CreativeTelescoping, DoubleTerm, creative_telescoping, verify,
};
use verin_summation::q_series::telescoping::{Telescoper, telescoper};
use verin_summation::reading::{Constant, Constants};

use crate::support::{constant, with_functions};

/// Which parameter has this name.
fn place(
    f: &FunctionField<'_, Constants<'_, '_>>,
    read: &dyn Fn(&str) -> Fraction<Constant>,
    name: &str,
) -> usize {
    let wanted = constant(read, name);
    (0..f.constants.count)
        .find(|index| f.constants.parameter(*index).unwrap() == wanted)
        .unwrap()
}

// The index is written `n` for `x = qᵏ` in these tests.

#[test]
fn geometric_and_pochhammer_sums() {
    with_functions(&["a", "q"], |f, read| {
        let base = Base::new(f, place(f, read, "q"))?;
        // Σ qᵏ = qᵏ/(q-1)
        assert_eq!(
            telescoper(&base, &read("q"), &f.one())?,
            Telescoper::Found(read("1/(q - 1)"))
        );
        // Σ qᵏ (a; q)ₖ = -(a; q)ₖ/a
        let ratio = base.pochhammer_ratio(&constant(read, "a"))?;
        assert_eq!(
            telescoper(&base, &ratio, &read("n"))?,
            Telescoper::Found(read("-1/a"))
        );
        // (a; q)₃ = (1-a)(1-aq)(1-aq²)
        let values = base.products(&ratio, 4)?.unwrap();
        assert_eq!(values[3], constant(read, "(1 - a)*(1 - a*q)*(1 - a*q^2)"));
        Ok(())
    });
}

/// The q-harmonic numbers `Σ 1/(1-qᵏ)` have no closed form of this kind.
#[test]
fn q_harmonic_numbers_do_not_telescope() {
    with_functions(&["q"], |f, read| {
        let base = Base::new(f, 0)?;
        assert_eq!(
            telescoper(&base, &f.one(), &read("1/(1 - n)"))?,
            Telescoper::Absent { exhaustive: true }
        );
        Ok(())
    });
}

/// The difference of two of them does, up to a constant.
#[test]
fn a_difference_of_q_harmonic_numbers_telescopes() {
    with_functions(&["q"], |f, read| {
        let base = Base::new(f, 0)?;
        let Telescoper::Found(y) = telescoper(&base, &f.one(), &read("1/(1 - q*n) - 1/(1 - n)"))?
        else {
            panic!("no telescoper");
        };
        let rest = f.subtract(&y, &read("1/(1 - n)"))?;
        assert!(f.constant_value(&rest).is_some());
        Ok(())
    });
}

/// `x⁻²` has the telescoper `x⁻²/(q⁻²-1)`.
#[test]
fn a_negative_power_telescopes() {
    with_functions(&["q"], |f, read| {
        let base = Base::new(f, 0)?;
        assert_eq!(
            telescoper(&base, &f.one(), &read("1/n^2"))?,
            Telescoper::Found(read("1/(n^2*(1/q^2 - 1))"))
        );
        Ok(())
    });
}

/// `q^(400 k)` telescopes, but powers of `x` down to `x⁻⁴⁰⁰` are possible,
/// which is above the limit. That is not the same as having no recurrence.
#[test]
fn a_limit_is_not_an_absence() {
    with_functions(&["m", "q"], |f, read| {
        let base = Base::new(f, place(f, read, "q"))?;
        let term = DoubleTerm {
            // More than the reader multiplies out.
            across: f.power(&read("q^200"), 2)?,
            along: f.one(),
            position: place(f, read, "m"),
        };
        assert_eq!(
            creative_telescoping(&base, &term, 1)?,
            CreativeTelescoping::Undecided(Limit::Degree)
        );
        Ok(())
    });
}

/// The q-binomial theorem: with `m = qⁿ` the sum of
/// `[n, k] q^(k(k-1)/2) (-z)ᵏ` satisfies `S(n+1) = (1 - z qⁿ) S(n)`.
#[test]
#[ignore = "slow: creative telescoping with three symbols"]
fn the_q_binomial_theorem_by_creative_telescoping() {
    with_functions(&["m", "q", "z"], |f, read| {
        let k = f.constants;
        let base = Base::new(f, place(f, read, "q"))?;
        let term = DoubleTerm {
            across: read("-z*(n - m)/(1 - q*n)"),
            along: read("(1 - q*m)*n/(n - q*m)"),
            position: place(f, read, "m"),
        };
        // The sum itself does not telescope, and that is an answer.
        assert_eq!(
            creative_telescoping(&base, &term, 0)?,
            CreativeTelescoping::Absent
        );
        let CreativeTelescoping::Found {
            recurrence: found,
            lowest: true,
        } = creative_telescoping(&base, &term, 2)?
        else {
            panic!("no recurrence of the lowest order");
        };
        assert_eq!(found.coefficients.len(), 2);
        assert_eq!(
            k.divide(&found.coefficients[0], &found.coefficients[1])?,
            constant(read, "z*m - 1")
        );
        let mut wrong = found.clone();
        wrong.coefficients[0] = k.add(&wrong.coefficients[0], &k.one())?;
        assert!(!verify(&base, &term, &wrong)?);
        // Nothing is no recurrence.
        let mut empty = found.clone();
        empty.coefficients = vec![k.zero(); 2];
        empty.certificate = f.zero();
        assert!(!verify(&base, &term, &empty)?);
        // At k = n + 1 the term is zero and the certificate has a pole, so
        // the boundary term there is not zero.
        let end = constant(read, "q*m");
        assert!(k.is_zero(&evaluate(k, &found.certificate.denominator, &end)?));
        // Quotients that do not fit together are refused.
        let wrong = DoubleTerm {
            along: read("(1 - q*m)*n/(n - m)"),
            ..term
        };
        assert!(creative_telescoping(&base, &wrong, 2).is_err());
        Ok(())
    });
}
