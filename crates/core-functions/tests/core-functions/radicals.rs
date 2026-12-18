//! Rational powers of positive rationals reach one canonical form:
//! `c · ∏ m_f^f` with integer bases `m_f > 1` pairwise coprime, each atom
//! once, and distinct exponents `0 < f < 1`.
use super::*;
use crate::properties::Generator;

fn power(ctx: &Ctx<'_>, base: Expr, top: i64, bottom: i64) -> Expr {
    ctx.power(base, fraction(ctx, top, bottom)).unwrap()
}

fn root(ctx: &Ctx<'_>, base: i64, top: i64, bottom: i64) -> Expr {
    power(ctx, integer(ctx, base), top, bottom)
}

fn times(ctx: &Ctx<'_>, factors: &[Expr]) -> Expr {
    ctx.construct_builtin(BuiltinFunction::Multiply, factors)
        .unwrap()
}

/// The node `base^(top/bottom)` as it is, without construction rules: a
/// canonical radical must construct to exactly this.
fn kept(ctx: &Ctx<'_>, base: i64, top: i64, bottom: i64) -> Expr {
    let expression = root(ctx, base, top, bottom);
    let arguments = arguments(ctx, expression, BuiltinFunction::Power);
    assert_eq!(arguments[0], integer(ctx, base));
    assert_eq!(arguments[1], fraction(ctx, top, bottom));
    expression
}

#[test]
fn square_factors_come_out_of_roots() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let root_three = kept(ctx, 3, 1, 2);
        let root_two = kept(ctx, 2, 1, 2);
        assert_eq!(
            root(ctx, 12, 1, 2),
            times(ctx, &[integer(ctx, 2), root_three])
        );
        assert_eq!(root(ctx, 8, 1, 2), times(ctx, &[integer(ctx, 2), root_two]));
        assert_eq!(
            root(ctx, 72, 1, 2),
            times(ctx, &[integer(ctx, 6), root_two])
        );
        // Integer parts of the exponent join the coefficient.
        assert_eq!(root(ctx, 2, 3, 2), times(ctx, &[integer(ctx, 2), root_two]));
        assert_eq!(
            root(ctx, 2, 7, 3),
            times(ctx, &[integer(ctx, 4), kept(ctx, 2, 1, 3)])
        );
        // Perfect powers fold as before.
        assert_eq!(power(ctx, fraction(ctx, 8, 27), 2, 3), fraction(ctx, 4, 9));
        Ok(())
    });
}

#[test]
fn perfect_power_bases_rescale_the_exponent() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let root_two = kept(ctx, 2, 1, 2);
        assert_eq!(root(ctx, 4, 1, 4), root_two);
        assert_eq!(root(ctx, 8, 1, 6), root_two);
        assert_eq!(root(ctx, 4, 1, 3), kept(ctx, 2, 2, 3));
        assert_eq!(root(ctx, 36, 1, 4), kept(ctx, 6, 1, 2));
        Ok(())
    });
}

#[test]
fn denominators_are_rationalized() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let root_two = kept(ctx, 2, 1, 2);
        let half = fraction(ctx, 1, 2);
        assert_eq!(root(ctx, 2, -1, 2), times(ctx, &[half, root_two]));
        assert_eq!(power(ctx, half, 1, 2), times(ctx, &[half, root_two]));
        assert_eq!(
            power(ctx, fraction(ctx, 2, 3), 1, 2),
            times(ctx, &[fraction(ctx, 1, 3), kept(ctx, 6, 1, 2)])
        );
        // 2^(-1/3) = 2^(2/3)/2.
        assert_eq!(root(ctx, 2, -1, 3), times(ctx, &[half, kept(ctx, 2, 2, 3)]));
        Ok(())
    });
}

#[test]
fn atoms_with_different_exponents_split() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        // 12^(1/3) = 2^(2/3) 3^(1/3).
        assert_eq!(
            root(ctx, 12, 1, 3),
            times(ctx, &[kept(ctx, 2, 2, 3), kept(ctx, 3, 1, 3)])
        );
        Ok(())
    });
}

#[test]
fn products_merge_equal_exponents_and_shared_atoms() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let root_two = kept(ctx, 2, 1, 2);
        let root_three = kept(ctx, 3, 1, 2);
        let root_six = kept(ctx, 6, 1, 2);
        assert_eq!(times(ctx, &[root_two, root_three]), root_six);
        assert_eq!(
            times(ctx, &[root_six, root_two]),
            times(ctx, &[integer(ctx, 2), root_three])
        );
        assert_eq!(
            times(ctx, &[root_two, kept(ctx, 2, 1, 3)]),
            kept(ctx, 2, 5, 6)
        );
        assert_eq!(times(ctx, &[root_two, root_two]), integer(ctx, 2));
        // Coprime bases with distinct exponents stay as they are.
        let mixed = times(ctx, &[root_two, kept(ctx, 3, 1, 3)]);
        assert_eq!(arguments(ctx, mixed, BuiltinFunction::Multiply).len(), 2);
        // The rational coefficient stays separate, and other factors stay.
        let x = symbol(ctx, "x");
        assert_eq!(
            times(ctx, &[x, root_two, integer(ctx, 3), root_three]),
            times(ctx, &[integer(ctx, 3), x, root_six])
        );
        // Like terms collect once the forms agree: √8 + √2 = 3√2.
        let sum = ctx.add(root(ctx, 8, 1, 2), root_two)?;
        assert_eq!(sum, times(ctx, &[integer(ctx, 3), root_two]));
        Ok(())
    });
}

#[test]
fn rational_powers_distribute_over_positive_radical_products() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        // (2√3)^(1/2) = 2^(1/2) 3^(1/4).
        let base = times(ctx, &[integer(ctx, 2), kept(ctx, 3, 1, 2)]);
        assert_eq!(
            power(ctx, base, 1, 2),
            times(ctx, &[kept(ctx, 2, 1, 2), kept(ctx, 3, 1, 4)])
        );
        // (√6/3)^2 stays the integer-power distribution: 2/3.
        let base = times(ctx, &[fraction(ctx, 1, 3), kept(ctx, 6, 1, 2)]);
        assert_eq!(ctx.power(base, integer(ctx, 2))?, fraction(ctx, 2, 3));
        // A negative coefficient goes to (-1)^(1/2) first: (-2√2)^(1/2) = 2^(3/4) I.
        let base = times(ctx, &[integer(ctx, -2), kept(ctx, 2, 1, 2)]);
        let i = root(ctx, -1, 1, 2);
        assert_eq!(power(ctx, base, 1, 2), times(ctx, &[kept(ctx, 2, 3, 4), i]));
        Ok(())
    });
}

#[test]
fn negative_bases_reach_the_positive_canonical_form() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let i = root(ctx, -1, 1, 2);
        assert_eq!(
            root(ctx, -12, 1, 2),
            times(ctx, &[integer(ctx, 2), kept(ctx, 3, 1, 2), i])
        );
        // √-2 √-3 = -√6.
        let product = times(ctx, &[root(ctx, -2, 1, 2), root(ctx, -3, 1, 2)]);
        assert_eq!(product, times(ctx, &[integer(ctx, -1), kept(ctx, 6, 1, 2)]));
        Ok(())
    });
}

fn big(ctx: &Ctx<'_>, value: &Integer) -> Expr {
    ctx.integer(value.clone()).unwrap()
}

#[test]
fn large_bases_use_trial_division_and_perfect_powers() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let run = ctx.run();
        let two = Integer::from_i64(2);
        // (3 · 2^200)^(1/2) = 2^100 √3, beyond 64 bits.
        let base = two.power(200, run)?.multiply(&Integer::from_i64(3), run)?;
        let expected = times(ctx, &[big(ctx, &two.power(100, run)?), kept(ctx, 3, 1, 2)]);
        assert_eq!(ctx.power(big(ctx, &base), fraction(ctx, 1, 2))?, expected);
        // Outside the exact budget the power stays: 2^(20001/2).
        let huge = power(ctx, integer(ctx, 2), 20_001, 2);
        assert_eq!(
            arguments(ctx, huge, BuiltinFunction::Power)[0],
            integer(ctx, 2)
        );
        Ok(())
    });
}

#[test]
#[ignore = "slow: perfect-power search on a 200-bit cofactor"]
fn large_squares_beyond_the_trial_bound_come_out() {
    with_context(|ctx| {
        let run = ctx.run();
        // The square of a 101-bit integer: (5 n^2)^(1/2) = n √5, whatever
        // the factors of n (small ones by trial division, the rest a square).
        let large = Integer::from_i64((1 << 61) - 1)
            .multiply(&Integer::from_i64(1 << 40), run)?
            .add(&Integer::from_i64(1));
        let base = large
            .multiply(&large, run)?
            .multiply(&Integer::from_i64(5), run)?;
        let expected = times(ctx, &[big(ctx, &large), kept(ctx, 5, 1, 2)]);
        assert_eq!(ctx.power(big(ctx, &base), fraction(ctx, 1, 2))?, expected);
        Ok(())
    });
}

/// Independently: the canonical form of `∏ base^(top/bottom)` for small
/// positive integer bases, by trial division.
fn expected(ctx: &Ctx<'_>, radicals: &[(i64, i64, i64)]) -> Expr {
    let run = ctx.run();
    let mut primes: Vec<(i64, Rational)> = Vec::new();
    for &(base, top, bottom) in radicals {
        let mut rest = base;
        let mut prime = 2;
        while rest > 1 {
            while rest % prime == 0 {
                rest /= prime;
                let exponent =
                    Rational::new(Integer::from_i64(top), Integer::from_i64(bottom), run).unwrap();
                match primes.iter_mut().find(|(p, _)| *p == prime) {
                    Some((_, total)) => *total = total.add(&exponent, run).unwrap(),
                    None => primes.push((prime, exponent)),
                }
            }
            prime += 1;
        }
    }
    let mut coefficient = Rational::from_integer(Integer::ONE);
    let mut groups: Vec<(Rational, i64)> = Vec::new();
    for (prime, total) in primes {
        let (whole, remainder) = total
            .numerator()
            .divide_floor(total.denominator(), run)
            .unwrap();
        let factor = Rational::from_integer(Integer::from_i64(prime))
            .power(whole.to_i64().unwrap(), run)
            .unwrap();
        coefficient = coefficient.multiply(&factor, run).unwrap();
        if remainder.is_zero() {
            continue;
        }
        let fraction = Rational::new(remainder, total.denominator().clone(), run).unwrap();
        match groups.iter_mut().find(|(f, _)| *f == fraction) {
            Some((_, base)) => *base *= prime,
            None => groups.push((fraction, prime)),
        }
    }
    let mut factors = vec![if coefficient.is_integer() {
        ctx.integer(coefficient.numerator().clone()).unwrap()
    } else {
        ctx.rational(coefficient).unwrap()
    }];
    for (exponent, base) in groups {
        let node = ctx
            .power(integer(ctx, base), ctx.rational(exponent).unwrap())
            .unwrap();
        // Each group's power is canonical on its own: kept as it is.
        assert_eq!(
            arguments(ctx, node, BuiltinFunction::Power)[0],
            integer(ctx, base)
        );
        factors.push(node);
    }
    times(ctx, &factors)
}

fn approximate(ctx: &Ctx<'_>, expression: Expr) -> f64 {
    match ctx.view(expression).unwrap() {
        NodeView::Integer(value) => value.to_i64().unwrap() as f64,
        NodeView::Rational(value) => {
            value.numerator().to_i64().unwrap() as f64
                / value.denominator().to_i64().unwrap() as f64
        }
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Multiply.id() => {
            arguments.iter().map(|&a| approximate(ctx, a)).product()
        }
        NodeView::Call {
            function,
            arguments: &[base, exponent],
        } if function == BuiltinFunction::Power.id() => {
            approximate(ctx, base).powf(approximate(ctx, exponent))
        }
        _ => panic!("not a radical product"),
    }
}

#[test]
#[ignore = "slow: seeded property sweep"]
fn equal_values_reach_the_same_node() {
    with_context(|ctx| {
        let mut generator = Generator(0x5eed_4ad1);
        let bottoms = [2, 3, 4, 6];
        for _ in 0..200 {
            let count = 1 + generator.next(4) as usize;
            let mut radicals = Vec::new();
            for _ in 0..count {
                let base = 2 + generator.next(40);
                let bottom = bottoms[generator.next(4) as usize];
                let top = generator.next(2 * bottom + 1) - bottom;
                radicals.push((base, top, bottom));
            }
            let want = expected(ctx, &radicals);
            // Left to right, right to left, and as one product.
            let factors: Vec<Expr> = radicals
                .iter()
                .map(|&(base, top, bottom)| root(ctx, base, top, bottom))
                .collect();
            let mut forward = integer(ctx, 1);
            for &factor in &factors {
                forward = ctx.multiply(forward, factor)?;
            }
            let mut backward = integer(ctx, 1);
            for &factor in factors.iter().rev() {
                backward = ctx.multiply(factor, backward)?;
            }
            assert_eq!(forward, want, "{radicals:?}");
            assert_eq!(backward, want, "{radicals:?}");
            assert_eq!(times(ctx, &factors), want, "{radicals:?}");
            let value: f64 = radicals
                .iter()
                .map(|&(base, top, bottom)| (base as f64).powf(top as f64 / bottom as f64))
                .product();
            let got = approximate(ctx, want);
            assert!(
                (got - value).abs() <= 1e-12 * value,
                "{radicals:?}: {got} vs {value}"
            );
        }
        Ok(())
    });
}
