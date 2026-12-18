use super::properties::Generator;
use super::*;
use verin_core_functions::infinite::{Infinite, infinite, value};

fn atom(ctx: &Ctx<'_>, which: Infinite) -> Expr {
    value(ctx, which).unwrap()
}

fn is_undefined(result: Result<Expr, Error>) -> bool {
    matches!(
        result,
        Err(Error {
            kind: ErrorKind::Undefined { .. },
            ..
        })
    )
}

#[test]
fn facts_say_signed_extended_reals_and_nonzero() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let infinity = atom(ctx, Infinite::Positive);
        let facts = ctx.facts(infinity)?;
        assert!(
            facts
                .domain
                .standard
                .contains(StandardDomain::EXTENDED_REALS)
        );
        assert!(!facts.domain.standard.contains(StandardDomain::REALS));
        assert!(!facts.domain.standard.contains(StandardDomain::COMPLEXES));
        assert!(facts.bits.contains(FactBits::POSITIVE));
        assert!(facts.bits.contains(FactBits::HAS_INFINITY));
        let negative = ctx.facts(atom(ctx, Infinite::Negative))?;
        assert!(negative.bits.contains(FactBits::NEGATIVE));
        let complex = ctx.facts(atom(ctx, Infinite::Complex))?;
        assert!(complex.bits.contains(FactBits::NONZERO));
        assert!(!complex.bits.contains(FactBits::POSITIVE));
        assert!(
            complex
                .domain
                .standard
                .contains(StandardDomain::EXTENDED_COMPLEXES)
        );
        // The bit reaches every ancestor.
        let x = symbol(ctx, "x");
        let sum = ctx.add(x, infinity)?;
        assert!(ctx.facts(sum)?.bits.contains(FactBits::HAS_INFINITY));
        assert!(!ctx.facts(x)?.bits.contains(FactBits::HAS_INFINITY));
        Ok(())
    });
}

#[test]
fn sums_absorb_finite_reals_and_reject_opposite_infinities() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let infinity = atom(ctx, Infinite::Positive);
        let negative = atom(ctx, Infinite::Negative);
        let complex = atom(ctx, Infinite::Complex);
        let three = integer(ctx, 3);
        let half = fraction(ctx, -1, 2);
        assert_eq!(ctx.add(infinity, three)?, infinity);
        assert_eq!(ctx.add(half, negative)?, negative);
        assert_eq!(ctx.add(infinity, infinity)?, infinity);
        assert_eq!(ctx.add(complex, three)?, complex);
        assert!(is_undefined(ctx.add(infinity, negative)));
        assert!(is_undefined(ctx.add(complex, complex)));
        assert!(is_undefined(ctx.add(complex, infinity)));
        // A complex symbol is not absorbed by a real infinity; finite
        // terms still collect beside it.
        let x = symbol(ctx, "x");
        let kept = ctx.add(x, infinity)?;
        assert_eq!(arguments(ctx, kept, BuiltinFunction::Add).len(), 2);
        assert_eq!(
            ctx.add(kept, three)?,
            ctx.construct_builtin(BuiltinFunction::Add, &[x, three, infinity])?
        );
        let minus_x = ctx.multiply(integer(ctx, -1), x)?;
        let with_three = ctx.add(kept, three)?;
        assert_eq!(ctx.add(with_three, minus_x)?, infinity);
        assert!(is_undefined(ctx.add(kept, negative)));
        // complex_infinity absorbs any finite term.
        assert_eq!(ctx.add(x, complex)?, complex);
        Ok(())
    });
}

#[test]
fn absorbing_a_pole_keeps_its_guard() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let x = symbol(ctx, "x");
        let reciprocal = ctx.power(x, integer(ctx, -1))?;
        let complex = atom(ctx, Infinite::Complex);
        let result = ctx.add(reciprocal, complex)?;
        let NodeView::Guarded { value, conditions } = ctx.view(result)? else {
            panic!("expected a guard");
        };
        assert_eq!(value, complex);
        assert_eq!(conditions.len(), 1);
        Ok(())
    });
}

#[test]
fn products_follow_the_sign_and_reject_zero() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let infinity = atom(ctx, Infinite::Positive);
        let negative = atom(ctx, Infinite::Negative);
        let complex = atom(ctx, Infinite::Complex);
        assert_eq!(ctx.multiply(integer(ctx, 2), infinity)?, infinity);
        assert_eq!(ctx.multiply(fraction(ctx, -1, 3), infinity)?, negative);
        assert_eq!(ctx.multiply(integer(ctx, -1), negative)?, infinity);
        assert_eq!(ctx.multiply(negative, negative)?, infinity);
        assert_eq!(ctx.multiply(infinity, negative)?, negative);
        assert_eq!(ctx.multiply(complex, integer(ctx, -5))?, complex);
        assert_eq!(ctx.multiply(complex, infinity)?, complex);
        assert!(is_undefined(ctx.multiply(integer(ctx, 0), infinity)));
        assert!(is_undefined(ctx.multiply(complex, integer(ctx, 0))));
        let root = ctx.power(integer(ctx, 2), fraction(ctx, 1, 2))?;
        assert_eq!(ctx.multiply(root, negative)?, negative);
        // Unknown sign: kept, with the known signs absorbed.
        let x = symbol(ctx, "x");
        let kept = ctx.multiply(x, infinity)?;
        assert_eq!(
            arguments(ctx, kept, BuiltinFunction::Multiply),
            &[x, infinity]
        );
        let flipped = ctx.multiply(integer(ctx, -2), kept)?;
        assert_eq!(
            flipped,
            ctx.construct_builtin(BuiltinFunction::Multiply, &[x, negative])?
        );
        assert_eq!(ctx.multiply(integer(ctx, -1), flipped)?, kept);
        // complex_infinity absorbs nonzero finite factors only.
        assert_eq!(
            ctx.multiply(x, complex)?,
            ctx.construct_builtin(BuiltinFunction::Multiply, &[x, complex])?
        );
        let imaginary = ctx.power(integer(ctx, -1), fraction(ctx, 1, 2))?;
        assert_eq!(ctx.multiply(imaginary, complex)?, complex);
        assert_eq!(
            arguments(
                ctx,
                ctx.multiply(imaginary, infinity)?,
                BuiltinFunction::Multiply
            )
            .len(),
            2
        );
        Ok(())
    });
}

#[test]
fn powers_of_and_to_infinities() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let infinity = atom(ctx, Infinite::Positive);
        let negative = atom(ctx, Infinite::Negative);
        let complex = atom(ctx, Infinite::Complex);
        let zero = integer(ctx, 0);
        let one = integer(ctx, 1);
        let power = |base, exponent| ctx.power(base, exponent);
        assert_eq!(power(infinity, integer(ctx, -1))?, zero);
        assert_eq!(power(negative, integer(ctx, -3))?, zero);
        assert_eq!(power(complex, integer(ctx, -1))?, zero);
        assert_eq!(power(infinity, integer(ctx, 3))?, infinity);
        assert_eq!(power(infinity, fraction(ctx, 1, 2))?, infinity);
        assert_eq!(power(negative, integer(ctx, 2))?, infinity);
        assert_eq!(power(negative, integer(ctx, 3))?, negative);
        assert_eq!(power(complex, integer(ctx, 2))?, complex);
        assert_eq!(power(infinity, zero)?, one);
        assert_eq!(power(negative, zero)?, one);
        assert_eq!(power(negative, fraction(ctx, -1, 2))?, zero);
        // (-∞)^(1/2) points along the imaginary axis: kept.
        let kept = power(negative, fraction(ctx, 1, 2))?;
        assert_eq!(
            arguments(ctx, kept, BuiltinFunction::Power),
            &[negative, fraction(ctx, 1, 2)]
        );
        assert_eq!(power(integer(ctx, 2), infinity)?, infinity);
        assert_eq!(power(integer(ctx, 2), negative)?, zero);
        assert_eq!(power(fraction(ctx, 1, 2), infinity)?, zero);
        assert_eq!(power(fraction(ctx, 1, 2), negative)?, infinity);
        assert_eq!(power(zero, infinity)?, zero);
        assert!(is_undefined(power(one, infinity)));
        assert!(is_undefined(power(one, negative)));
        assert!(is_undefined(power(zero, negative)));
        assert_eq!(power(infinity, infinity)?, infinity);
        assert_eq!(power(infinity, negative)?, zero);
        // 1/∞ through a product.
        let x = symbol(ctx, "x");
        let quotient = ctx.multiply(x, power(infinity, integer(ctx, -1))?)?;
        assert_eq!(quotient, zero);
        Ok(())
    });
}

/// A value of the extended reals, or undefined.
#[derive(Clone, Debug, PartialEq)]
enum Model {
    Finite(Rational),
    Positive,
    Negative,
    Undefined,
}

fn model_add(ctx: &Ctx<'_>, a: &Model, b: &Model) -> Model {
    use Model::*;
    match (a, b) {
        (Undefined, _) | (_, Undefined) => Undefined,
        (Positive, Negative) | (Negative, Positive) => Undefined,
        (Positive, _) | (_, Positive) => Positive,
        (Negative, _) | (_, Negative) => Negative,
        (Finite(x), Finite(y)) => Finite(x.add(y, ctx.run()).unwrap()),
    }
}

fn model_multiply(ctx: &Ctx<'_>, a: &Model, b: &Model) -> Model {
    use Model::*;
    let sign = |m: &Model| match m {
        Finite(x) => x.signum(),
        Positive => 1,
        Negative => -1,
        Undefined => 0,
    };
    match (a, b) {
        (Undefined, _) | (_, Undefined) => Undefined,
        (Finite(x), Finite(y)) => Finite(x.multiply(y, ctx.run()).unwrap()),
        _ => match sign(a) * sign(b) {
            0 => Undefined,
            1 => Positive,
            _ => Negative,
        },
    }
}

fn read(ctx: &Ctx<'_>, e: Expr) -> Model {
    match ctx.view(e).unwrap() {
        NodeView::Integer(n) => Model::Finite(Rational::from_integer(n.clone())),
        NodeView::Rational(q) => Model::Finite(q.clone()),
        _ => match infinite(ctx, e).unwrap() {
            Some(Infinite::Positive) => Model::Positive,
            Some(Infinite::Negative) => Model::Negative,
            _ => panic!("not a value of the model"),
        },
    }
}

/// Sums and products of small rationals and `±∞`, built in a random order
/// and grouping, agree with the extended reals: never a finite value where
/// the model has an infinity, and `Undefined` exactly where the model is.
#[test]
fn extended_real_arithmetic_matches_the_model() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let mut generator = Generator(0x1f1f);
        for _ in 0..40 {
            let mut leaves = Vec::new();
            for _ in 0..4 {
                leaves.push(match generator.next(6) {
                    0 => atom(ctx, Infinite::Positive),
                    1 => atom(ctx, Infinite::Negative),
                    _ => fraction(ctx, generator.next(7) - 3, generator.next(3) + 1),
                });
            }
            let multiply = generator.next(2) == 0;
            let combine = |a: Expr, b: Expr| {
                if multiply {
                    ctx.multiply(a, b)
                } else {
                    ctx.add(a, b)
                }
            };
            let model = |a: &Model, b: &Model| {
                if multiply {
                    model_multiply(ctx, a, b)
                } else {
                    model_add(ctx, a, b)
                }
            };
            let expected = leaves
                .iter()
                .map(|&leaf| read(ctx, leaf))
                .reduce(|a, b| model(&a, &b))
                .unwrap();
            // Left to right, and all at once in reverse order.
            let mut folded = Ok(leaves[0]);
            for &leaf in &leaves[1..] {
                folded = folded.and_then(|built| combine(built, leaf));
            }
            let function = if multiply {
                BuiltinFunction::Multiply
            } else {
                BuiltinFunction::Add
            };
            let mut reversed = leaves.clone();
            reversed.reverse();
            let at_once = ctx.construct_builtin(function, &reversed);
            for built in [folded, at_once] {
                match &expected {
                    Model::Undefined => assert!(is_undefined(built)),
                    value => assert_eq!(&read(ctx, built?), value),
                }
            }
        }
        Ok(())
    });
}
