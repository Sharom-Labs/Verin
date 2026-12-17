//! Greatest common divisors.

use cedar_arithmetic::Integer;
use cedar_execution::InterruptKind;

use crate::support::{CASES, Generator, MANY_CASES, expired_run, integer, parse, run};

fn divides(divisor: &Integer, value: &Integer) -> bool {
    let (_, remainder) = value.divide_floor(divisor, &run()).unwrap();
    remainder.is_zero()
}

/// gcd(a, b) is the non-negative common divisor g with gcd(a/g, b/g) = 1:
/// checking this characterizes the gcd completely.
fn check_gcd(left: &Integer, right: &Integer) {
    let run = run();
    let gcd = left.gcd(right, &run).unwrap();
    assert_eq!(gcd, right.gcd(left, &run).unwrap());
    if left.is_zero() && right.is_zero() {
        assert_eq!(gcd, Integer::ZERO);
        return;
    }
    assert_eq!(gcd.signum(), 1);
    assert!(divides(&gcd, left) && divides(&gcd, right));
    let (left_cofactor, _) = left.divide_floor(&gcd, &run).unwrap();
    let (right_cofactor, _) = right.divide_floor(&gcd, &run).unwrap();
    assert_eq!(
        left_cofactor.gcd(&right_cofactor, &run).unwrap(),
        Integer::ONE
    );
}

#[test]
fn known_values() {
    let run = run();
    assert_eq!(
        Integer::ZERO.gcd(&Integer::ZERO, &run).unwrap(),
        Integer::ZERO
    );
    assert_eq!(integer(-12).gcd(&Integer::ZERO, &run).unwrap(), integer(12));
    assert_eq!(integer(12).gcd(&integer(-18), &run).unwrap(), integer(6));
    assert_eq!(integer(17).gcd(&integer(5), &run).unwrap(), Integer::ONE);
    // |i64::MIN| = 2^63 does not fit in i64.
    let minimum = Integer::from_i64(i64::MIN);
    assert_eq!(
        minimum.gcd(&Integer::ZERO, &run).unwrap(),
        Integer::from_u64(1 << 63)
    );
    assert_eq!(
        minimum.gcd(&minimum, &run).unwrap(),
        Integer::from_u64(1 << 63)
    );
    assert_eq!(
        integer(1 << 100).gcd(&integer(3 << 70), &run).unwrap(),
        integer(1 << 70)
    );
}

#[test]
fn characterizes_on_random_values() {
    let mut generator = Generator::new(30);
    for _ in 0..CASES {
        check_gcd(&generator.integer(4), &generator.integer(4));
    }
}

#[test]
fn scales_with_a_common_factor() {
    // gcd(a c, b c) = |c| gcd(a, b), with a large shared factor so the
    // multi-limb (Lehmer) path does real work.
    let run = run();
    let mut generator = Generator::new(31);
    for _ in 0..CASES / 4 {
        let a = generator.integer(4);
        let b = generator.integer(4);
        let c = generator.nonzero_integer(5);
        let expected = c.abs().multiply(&a.gcd(&b, &run).unwrap(), &run).unwrap();
        let ac = a.multiply(&c, &run).unwrap();
        let bc = b.multiply(&c, &run).unwrap();
        assert_eq!(ac.gcd(&bc, &run).unwrap(), expected);
    }
}

#[test]
fn consecutive_fibonacci_numbers_are_coprime() {
    // The worst case for Euclid's algorithm, with ~300-bit values.
    let run = run();
    let mut previous = Integer::ONE;
    let mut current = Integer::ONE;
    for _ in 0..430 {
        let next = previous.add(&current);
        previous = current;
        current = next;
    }
    assert!(current.bit_length() > 290);
    assert_eq!(current.gcd(&previous, &run).unwrap(), Integer::ONE);
    let doubled = current.add(&current);
    assert_eq!(
        doubled.gcd(&previous.add(&previous), &run).unwrap(),
        integer(2)
    );
}

#[test]
#[ignore = "slow sweep"]
fn characterizes_on_random_values_many() {
    let mut generator = Generator::new(32);
    for _ in 0..MANY_CASES {
        check_gcd(&generator.integer(10), &generator.integer(10));
    }
}

#[test]
fn big_gcd_stops_when_the_time_limit_has_passed() {
    let mut generator = Generator::new(33);
    let a = generator.integer_of_length(50);
    let b = generator.integer_of_length(50);
    let interrupt = a.gcd(&b, &expired_run()).unwrap_err();
    assert!(matches!(interrupt.kind, InterruptKind::TimeLimit { .. }));
}

#[test]
fn known_big_gcd() {
    // Stored from Python: gcd((2**127 - 1) 3**80 5**30, (2**127 - 1) 7**40 3**20).
    let run = run();
    let left = parse(
        "23421243915765947371543917663281191089240215139304874960182352189981555064140819013118743896484375",
    );
    let right =
        parse("3777079659430997223932397868759510869624334781823887460541123400115838080645412527");
    let expected = parse("593245624457643317342501508006294035772738364527");
    assert_eq!(left.gcd(&right, &run).unwrap(), expected);
}
