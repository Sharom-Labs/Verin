use verin_summation::difference_field::{Element, ProductError, Telescoper, Tower};
use verin_summation::field::{Field, FunctionField};
use verin_summation::reading::{Constant, Constants};

use crate::support::{constant, integers, with_functions};

type Functions<'b, 'c, 'w> = FunctionField<'b, Constants<'c, 'w>>;

fn times(
    f: &Functions<'_, '_, '_>,
    a: &Element<Constant>,
    b: &Element<Constant>,
) -> Element<Constant> {
    a.multiply(f, b).unwrap()
}

/// The telescoper, compared with sums added one by one.
fn assert_sum(tower: &Tower<'_, Constants<'_, '_>>, summand: &Element<Constant>) {
    let k = tower.functions.constants;
    let Telescoper::Found(g) = tower.telescoper(summand).unwrap() else {
        panic!("no telescoper of {summand:?}");
    };
    assert!(tower.telescopes(summand, &g).unwrap());
    let values = tower.values(&g, 5).unwrap();
    let terms = tower.values(summand, 4).unwrap();
    let mut total = values[0].clone();
    for (term, value) in terms.iter().zip(&values[1..]) {
        total = k.add(&total, term).unwrap();
        assert_eq!(total, *value);
    }
}

fn assert_none(tower: &Tower<'_, Constants<'_, '_>>, summand: &Element<Constant>) {
    assert_eq!(
        tower.telescoper(summand).unwrap(),
        Telescoper::Absent { exhaustive: true }
    );
}

/// `Σ H(k-1)` is `(n-1) H(n-1)` up to terms without `H`.
#[test]
#[ignore = "slow: the telescoper and its values"]
fn harmonic_numbers() {
    with_functions(&[], |f, read| {
        let mut tower = Tower::new(f, 1);
        let inverse = tower.rational(read("1/n"));
        let h = tower.adjoin_sum(&inverse)?;
        assert_sum(&tower, &h);
        Ok(())
    });
}

/// `Σ H(k-1)/k` needs the harmonic numbers of order two.
#[test]
fn harmonic_numbers_of_order_two_are_missed() {
    with_functions(&[], |f, read| {
        let mut tower = Tower::new(f, 1);
        let inverse = tower.rational(read("1/n"));
        let h = tower.adjoin_sum(&inverse)?;
        assert_none(&tower, &times(f, &h, &inverse));
        Ok(())
    });
}

#[test]
#[ignore = "slow: harmonic numbers to the third power"]
fn powers_of_harmonic_numbers() {
    with_functions(&[], |f, read| {
        // h(n) = H(n-1), starting from 1.
        let mut tower = Tower::new(f, 1);
        let inverse = tower.rational(read("1/n"));
        let h = tower.adjoin_sum(&inverse)?;
        assert_eq!(tower.sums().len(), 1);
        assert_eq!(tower.values(&h, 3)?[2], constant(read, "3/2"));
        let n = tower.rational(read("n"));
        let square = times(f, &h, &h);
        for summand in [
            h.clone(),
            times(f, &n, &h),
            square.clone(),
            times(f, &n, &square),
            times(f, &h, &tower.rational(read("1/(n*(n + 1))"))),
        ] {
            assert_sum(&tower, &summand);
        }
        // Σ H(k)/k needs the harmonic numbers of order two.
        let quotient = times(f, &h, &inverse);
        assert_none(&tower, &quotient);
        assert_none(&tower, &times(f, &square, &inverse).add(f, &h)?);
        tower.adjoin_sum(&tower.rational(read("1/n^2")))?;
        assert_eq!(tower.sums().len(), 2);
        assert_sum(&tower, &quotient);
        Ok(())
    });
}

/// A sum with a telescoper is not adjoined: `Σ_{j=1}^{n-1} 1/(j(j+1))`.
#[test]
fn a_sum_in_the_field_stays_there() {
    with_functions(&[], |f, read| {
        let mut tower = Tower::new(f, 1);
        let sum = tower.adjoin_sum(&tower.rational(read("1/(n*(n + 1))")))?;
        assert!(tower.sums().is_empty());
        assert_eq!(sum.as_rational(f), Some(read("1 - 1/n")));
        Ok(())
    });
}

#[test]
fn a_factorial_times_its_index() {
    with_functions(&[], |f, read| {
        let mut tower = Tower::new(f, 1);
        let factorial = tower.adjoin_product(&read("n + 1"))?.unwrap();
        assert_sum(&tower, &times(f, &tower.rational(read("n")), &factorial));
        assert_none(&tower, &factorial);
        Ok(())
    });
}

#[test]
#[ignore = "slow: two products in one field"]
fn factorials_and_powers() {
    with_functions(&[], |f, read| {
        let mut tower = Tower::new(f, 1);
        let factorial = tower.adjoin_product(&read("n + 1"))?.unwrap();
        let power = tower.adjoin_product(&read("2"))?.unwrap();
        assert!(tower.is_exhaustive());
        let n = tower.rational(read("n"));
        assert_sum(&tower, &times(f, &n, &factorial));
        assert_sum(&tower, &times(f, &n, &power));
        // Σ k!, Σ 2^k/k, and Σ 2^k k! have no closed form here.
        assert_none(&tower, &factorial);
        assert_none(&tower, &times(f, &power, &tower.rational(read("1/n"))));
        assert_none(&tower, &times(f, &power, &factorial));
        Ok(())
    });
}

/// `4ⁿ`, `(-2)ⁿ`, and `2ⁿ n` are written with `2ⁿ` and the sign, but `2ⁿ`
/// is not rational in `4ⁿ`.
#[test]
fn products_are_kept_independent() {
    with_functions(&[], |f, read| {
        let mut tower = Tower::new(f, 1);
        let two = tower.adjoin_product(&read("2"))?.unwrap();
        assert_eq!(
            tower.adjoin_product(&read("4"))?.unwrap(),
            times(f, &two, &two)
        );
        assert_eq!(
            tower.adjoin_product(&read("-2"))?.unwrap(),
            times(f, &two, &tower.sign())
        );
        assert_eq!(
            tower.adjoin_product(&read("2*(n + 1)/n"))?.unwrap(),
            times(f, &two, &tower.rational(read("n")))
        );
        assert_eq!(tower.products().len(), 1);
        let mut tower = Tower::new(f, 1);
        tower.adjoin_product(&read("4"))?.unwrap();
        assert_eq!(
            tower.adjoin_product(&read("2"))?,
            Err(ProductError::Dependent)
        );
        assert_eq!(
            tower.adjoin_product(&read("n - 3"))?,
            Err(ProductError::Singular)
        );
        Ok(())
    });
}

#[test]
#[ignore = "slow: two sums and the sign"]
fn alternating_harmonic_sums() {
    with_functions(&[], |f, read| {
        let mut tower = Tower::new(f, 1);
        let h = tower.adjoin_sum(&tower.rational(read("1/n")))?;
        let signed = times(f, &h, &tower.sign());
        // Σ (-1)^k H(k) needs Σ (-1)^k/k.
        assert_none(&tower, &signed);
        let alternating = times(f, &tower.sign(), &tower.rational(read("1/n")));
        tower.adjoin_sum(&alternating)?;
        assert_eq!(tower.sums().len(), 2);
        assert_sum(&tower, &signed);
        Ok(())
    });
}

/// Creative telescoping: with `t(a, n) = C(a, n)` and a symbol `a`, the
/// pair `2 t(a, n) - t(a+1, n)` has a telescoper, so the sums over all `n`
/// double with each step of `a`.
#[test]
#[ignore = "slow: creative telescoping of a binomial coefficient"]
fn a_recurrence_in_a_parameter() {
    with_functions(&["a"], |f, read| {
        let k = f.constants;
        let mut tower = Tower::new(f, 0);
        let binomial = tower.adjoin_product(&read("(a - n)/(n + 1)"))?.unwrap();
        let next = times(f, &binomial, &tower.rational(read("(a + 1)/(a + 1 - n)")));
        let found = tower.telescopers(&[binomial, next])?;
        let (_, c) = found.basis.iter().find(|(_, c)| !k.is_zero(&c[1])).unwrap();
        assert_eq!(k.divide(&c[0], &c[1])?, integers(k, &[-2])[0]);
        Ok(())
    });
}
