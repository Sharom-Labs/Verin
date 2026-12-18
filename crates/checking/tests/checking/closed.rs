//! The extracted decision must not use totalized values or guess at atoms.
use verin_arithmetic::{Integer, Rational};
use verin_checking::core::closed::{Exact, Kind, Op, Property, Relation, eval, eval_property};
use verin_checking::core::gaussian::Gaussian;
use verin_execution::Run;

fn binary(op: Op, x: Kind, y: Kind) -> Kind {
    Kind::Binary(op, Box::new(x), Box::new(y))
}

#[test]
fn undefined_comparisons_and_unknown_atoms_are_distinct() {
    let test = verin_test_support::start();
    let run = Run::unlimited();
    let table = [
        Rational::ZERO,
        Rational::from_integer(Integer::from_i64(-1)),
    ];
    let bad = || binary(Op::Power(None), Kind::Literal(0), Kind::Literal(1));
    let test_side = |strict| {
        binary(
            Op::Compare(Relation::NotEqual, strict),
            bad(),
            Kind::Literal(0),
        )
    };
    assert!(matches!(
        eval(&bad(), &table, &run).unwrap(),
        Exact::Undefined
    ));
    assert!(matches!(
        eval(&test_side(false), &table, &run).unwrap(),
        Exact::Boolean(false)
    ));
    assert!(matches!(
        eval(&test_side(true), &table, &run).unwrap(),
        Exact::Undefined
    ));
    let assume = |result| {
        eval_property(
            &Property::Assume(test_side(false), Kind::Literal(0), result),
            &table,
            &run,
        )
        .unwrap()
    };
    assert!(assume(bad()));
    assert!(!assume(Kind::Atom(0)));
    assert!(!assume(Kind::Literal(0)));
    test.finish();
}

#[test]
fn closed_polynomial_values_match_native_integer_arithmetic() {
    let test = verin_test_support::start();
    let run = Run::unlimited();
    for x in -5..=5 {
        let table = [x, 2, 3].map(|i| Rational::from_integer(Integer::from_i64(i)));
        let e = || {
            binary(
                Op::Multiply,
                Kind::Literal(0),
                binary(
                    Op::Add,
                    Kind::Literal(2),
                    binary(Op::Power(None), Kind::Literal(0), Kind::Literal(1)),
                ),
            )
        };
        let value = x * x * x + 3 * x;
        for y in [value, value + 1] {
            assert_eq!(
                eval_property(&Property::Value(Gaussian::from_i64(y), e()), &table, &run).unwrap(),
                y == value
            );
        }
    }
    test.finish();
}

#[test]
fn zero_base_uses_the_real_part_of_the_complex_exponent() {
    let test = verin_test_support::start();
    let run = Run::unlimited();
    let table = [
        Rational::ZERO,
        Rational::from_integer(Integer::from_i64(-1)),
        Rational::new(Integer::ONE, Integer::from_i64(2), &run).unwrap(),
        Rational::ONE,
    ];
    let i = || {
        binary(
            Op::Power(Some(Rational::ONE)),
            Kind::Literal(1),
            Kind::Literal(2),
        )
    };
    let raise = |exponent| {
        eval(
            &binary(Op::Power(None), Kind::Literal(0), exponent),
            &table,
            &run,
        )
        .unwrap()
    };
    assert!(matches!(raise(i()), Exact::Undefined));
    assert!(
        matches!(raise(binary(Op::Add,Kind::Literal(3),i())),Exact::Number(z) if z==Gaussian::ZERO)
    );
    assert!(matches!(raise(Kind::Literal(0)),Exact::Number(z) if z==Gaussian::ONE));
    test.finish();
}
