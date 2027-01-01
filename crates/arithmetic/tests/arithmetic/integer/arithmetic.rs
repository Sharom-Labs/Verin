//! Addition, subtraction, multiplication, and floor division.

use verin_arithmetic::{ArithmeticError, ExactDivisor, Integer};
use verin_execution::InterruptKind;

use crate::support::{
    CASES, FEW_CASES, Generator, MANY_CASES, expired_run, from_limbs, integer, parse, run,
    unexpired_run,
};

/// Floor division on `i128`, the reference.
fn floor_divide(dividend: i128, divisor: i128) -> (i128, i128) {
    let mut quotient = dividend / divisor;
    let mut remainder = dividend % divisor;
    if remainder != 0 && (remainder < 0) != (divisor < 0) {
        quotient -= 1;
        remainder += divisor;
    }
    (quotient, remainder)
}

fn check_against_i128(generator: &mut Generator) {
    let run = run();
    let left = generator.i128_value();
    let right = generator.i128_value();
    let (a, b) = (integer(left), integer(right));
    assert_eq!(a.add(&b).to_i128(), Some(left + right), "{left} + {right}");
    assert_eq!(a.clone().add_owned(b.clone()).to_i128(), Some(left + right));
    assert_eq!(
        a.subtract(&b).to_i128(),
        Some(left - right),
        "{left} - {right}"
    );

    let (small_left, small_right) = (generator.i128_half(), generator.i128_half());
    let product = integer(small_left)
        .multiply(&integer(small_right), &run)
        .unwrap();
    assert_eq!(product.to_i128(), Some(small_left * small_right));

    if right != 0 {
        let (quotient, remainder) = a.divide_floor(&b, &run).unwrap();
        let (expected_quotient, expected_remainder) = floor_divide(left, right);
        assert_eq!(
            quotient.to_i128(),
            Some(expected_quotient),
            "{left} / {right}"
        );
        assert_eq!(
            remainder.to_i128(),
            Some(expected_remainder),
            "{left} % {right}"
        );
    }
}

#[test]
fn matches_i128_arithmetic() {
    let mut generator = Generator::new(10);
    for _ in 0..CASES {
        check_against_i128(&mut generator);
    }
}

#[test]
#[ignore = "slow sweep"]
fn matches_i128_arithmetic_many() {
    let mut generator = Generator::new(11);
    for _ in 0..MANY_CASES {
        check_against_i128(&mut generator);
    }
}

#[test]
fn small_operations_overflow_into_big() {
    let run = run();
    let maximum = Integer::from_i64(i64::MAX);
    let minimum = Integer::from_i64(i64::MIN);
    assert_eq!(
        maximum.add(&Integer::ONE).to_i128(),
        Some(i64::MAX as i128 + 1)
    );
    assert_eq!(
        minimum.subtract(&Integer::ONE).to_i128(),
        Some(i64::MIN as i128 - 1)
    );
    assert_eq!(
        minimum.multiply(&minimum, &run).unwrap().to_i128(),
        Some(i64::MIN as i128 * i64::MIN as i128)
    );
    let (quotient, remainder) = minimum.divide_floor(&integer(-1), &run).unwrap();
    assert_eq!(quotient, Integer::from_u64(1 << 63));
    assert_eq!(remainder, Integer::ZERO);
}

#[test]
fn fused_integer_products_preserve_signed_sums() {
    let run = run();
    let mut generator = Generator::new(91);
    for _ in 0..FEW_CASES {
        let a = generator.integer(8);
        let b = generator.integer(8);
        let c = generator.integer(8);
        let d = generator.integer(8);
        let expected = a
            .multiply(&b, &run)
            .unwrap()
            .add(&c.multiply(&d, &run).unwrap());
        assert_eq!(a.try_sum_products(Some(&b), &c, &d), Some(expected));
        let expected = a.add(&c.multiply(&d, &run).unwrap());
        assert_eq!(a.try_sum_products(None, &c, &d), Some(expected));
    }
    let large = from_limbs(false, &[u64::MAX; 8]);
    let next = large.add(&Integer::ONE);
    // A difference of two wide products collapses to a signed unit:
    // (a+1)(a-1) - a*a = -1.
    assert_eq!(
        next.try_sum_products(
            Some(&large.subtract(&Integer::ONE)),
            &large.negate(),
            &large
        ),
        Some(integer(-1)),
    );
}

#[test]
fn fused_products_use_the_spare_word_for_carries_and_sign() {
    let m = Integer::ONE.shift_left(23 * 64);
    let n = Integer::ONE.shift_left(24 * 64);
    let a = m.subtract(&Integer::ONE);
    let b = n.subtract(&Integer::ONE);
    // Both inputs have every magnitude word set. The exact sum needs
    // one more word than either product, for either overall sign.
    let twice_product = Integer::ONE
        .shift_left(47 * 64)
        .subtract(&m)
        .subtract(&n)
        .add(&Integer::ONE)
        .shift_left(1);
    for (a_signed, expected) in [
        (a.clone(), twice_product.clone()),
        (a.negate(), twice_product.negate()),
    ] {
        assert_eq!(
            a_signed.try_sum_products(Some(&b), &a_signed, &b),
            Some(expected)
        );
    }
    // Opposite signs at the cap: full-width borrow to -1, and the reverse
    // order gives +1. Equality must canonicalize to ordinary zero.
    let prev = a.subtract(&Integer::ONE);
    assert_eq!(
        m.try_sum_products(Some(&prev), &a.negate(), &a),
        Some(integer(-1))
    );
    assert_eq!(
        a.try_sum_products(Some(&a), &m.negate(), &prev),
        Some(Integer::ONE)
    );
    assert_eq!(
        a.try_sum_products(Some(&b), &b.negate(), &a),
        Some(Integer::ZERO)
    );
}

#[test]
fn big_results_shrink_back_to_small() {
    let run = run();
    let big = integer(1 << 70);
    assert_eq!(big.subtract(&big), Integer::from_i64(0));
    assert_eq!(big.add(&integer(1 - (1 << 70))), Integer::from_i64(1));
    let (quotient, remainder) = big.divide_floor(&integer(1 << 69), &run).unwrap();
    assert_eq!(quotient, Integer::from_i64(2));
    assert_eq!(remainder, Integer::from_i64(0));
}

#[test]
fn owned_addition_keeps_carries_borrows_and_cancellation() {
    let power = Integer::ONE.shift_left(192);
    let below = from_limbs(false, &[u64::MAX; 3]);
    assert_eq!(below.clone().add_owned(Integer::ONE), power);
    assert_eq!(Integer::from_i64(-1).add_owned(power.clone()), below);
    assert_eq!(power.negate().add_owned(below), Integer::from_i64(-1));
    assert_eq!(power.clone().add_owned(power.negate()), Integer::ZERO);
}

#[test]
fn multiplying_in_place_keeps_the_exact_sign_and_carry() {
    let run = run();
    let wide = (1_i128 << 94) + u64::MAX as i128;
    for (left, right) in [
        (1_i128 << 63, -1),
        (-wide, 0),
        (wide, -(1 << 31) + 1),
        (-wide, u32::MAX as i128),
        (1 << 64, (1 << 63) - 1),
        (3, (1 << 65) + 1),
    ] {
        let mut value = integer(left);
        value.multiply_assign(&integer(right), &run).unwrap();
        assert_eq!(value, integer(left * right));
    }
}

#[test]
fn prepared_division_checks_exactness_and_preserves_sign() {
    let run = run();
    assert!(ExactDivisor::new(&Integer::ZERO).is_none());
    let mut generator = Generator::new(49);
    for case in 0..CASES {
        let mut d = generator.integer(4).abs().add(&integer(3));
        d = d.shift_left((case % 71) as u64);
        if case % 2 != 0 {
            d = d.negate();
        }
        let q = generator.integer(5);
        let product = q.multiply(&d, &run).unwrap();
        let mut prepared = ExactDivisor::new(&d).unwrap();
        assert_eq!(
            prepared.quotient(&product.add(&Integer::ONE), &run),
            Ok(None)
        );
        assert_eq!(prepared.quotient(&product, &run), Ok(Some(q)));
        assert_eq!(
            prepared.quotient(&Integer::ZERO, &run),
            Ok(Some(Integer::ZERO))
        );
    }
    for d in [integer(-1), integer(1 << 108), integer(-(1 << 108))] {
        let q = integer(i128::MIN);
        let product = q.multiply(&d, &run).unwrap();
        let mut prepared = ExactDivisor::new(&d).unwrap();
        assert_eq!(prepared.quotient(&product, &run), Ok(Some(q)));
        if d != integer(-1) {
            assert_eq!(
                prepared.quotient(&product.add(&Integer::ONE), &run),
                Ok(None)
            );
        }
    }
}

fn check_ring_laws(generator: &mut Generator, max_limbs: usize) {
    let run = run();
    let a = generator.integer(max_limbs);
    let b = generator.integer(max_limbs);
    let c = generator.integer(max_limbs);
    let multiply = |x: &Integer, y: &Integer| x.multiply(y, &run).unwrap();

    assert_eq!(a.add(&b), b.add(&a));
    assert_eq!(a.add(&b).add(&c), a.add(&b.add(&c)));
    assert_eq!(a.add(&Integer::ZERO), a);
    assert_eq!(a.add(&a.negate()), Integer::ZERO);
    assert_eq!(a.subtract(&b), a.add(&b.negate()));
    assert_eq!(a.subtract(&b).add(&b), a);

    assert_eq!(multiply(&a, &b), multiply(&b, &a));
    assert_eq!(
        multiply(&multiply(&a, &b), &c),
        multiply(&a, &multiply(&b, &c))
    );
    assert_eq!(multiply(&a, &Integer::ONE), a);
    assert_eq!(multiply(&a, &Integer::ZERO), Integer::ZERO);
    assert_eq!(
        multiply(&a, &b.add(&c)),
        multiply(&a, &b).add(&multiply(&a, &c))
    );
    assert_eq!(multiply(&a.negate(), &b), multiply(&a, &b).negate());
}

#[test]
fn ring_laws_hold() {
    let mut generator = Generator::new(12);
    for _ in 0..CASES {
        check_ring_laws(&mut generator, 4);
    }
}

#[test]
#[ignore = "slow sweep"]
fn ring_laws_hold_many() {
    let mut generator = Generator::new(13);
    for _ in 0..MANY_CASES {
        check_ring_laws(&mut generator, 12);
    }
}

#[test]
fn karatsuba_sized_products_obey_the_ring_laws() {
    // Operands above the Karatsuba threshold, balanced and unbalanced.
    let run = run();
    let mut generator = Generator::new(14);
    for (left_length, right_length) in [(34, 34), (68, 33)] {
        let a = generator.integer_of_length(left_length);
        let b = generator.integer_of_length(right_length);
        let c = generator.integer_of_length(right_length);
        let ab = a.multiply(&b, &run).unwrap();
        assert_eq!(ab, b.multiply(&a, &run).unwrap());
        let a_bc = a.multiply(&b.add(&c), &run).unwrap();
        assert_eq!(a_bc, ab.add(&a.multiply(&c, &run).unwrap()));
        if !b.is_zero() {
            let (quotient, remainder) = ab.divide_floor(&b, &run).unwrap();
            assert_eq!(quotient, a);
            assert_eq!(remainder, Integer::ZERO);
        }
    }
}

#[test]
fn product_of_all_ones_limbs() {
    // (2^(64 n) - 1)^2 = 2^(128 n) - 2^(64 n + 1) + 1 for n = 40 (Karatsuba).
    let run = run();
    let all_ones = from_limbs(false, &[u64::MAX; 40]);
    let square = all_ones.multiply(&all_ones, &run).unwrap();
    let mut expected_limbs = vec![0u64; 80];
    expected_limbs[0] = 1;
    for limb in expected_limbs.iter_mut().take(80).skip(40) {
        *limb = u64::MAX;
    }
    expected_limbs[40] = u64::MAX - 1;
    assert_eq!(square, from_limbs(false, &expected_limbs));
}

fn check_floor_division(generator: &mut Generator, max_limbs: usize) {
    let run = run();
    let dividend = generator.integer(max_limbs);
    let divisor = generator.nonzero_integer(max_limbs);
    let (quotient, remainder) = dividend.divide_floor(&divisor, &run).unwrap();
    assert_eq!(
        quotient.multiply(&divisor, &run).unwrap().add(&remainder),
        dividend
    );
    assert!(remainder.abs() < divisor.abs());
    assert!(remainder.is_zero() || remainder.signum() == divisor.signum());

    // (a * b) / b == a exactly.
    let product = dividend.multiply(&divisor, &run).unwrap();
    let (exact, zero) = product.divide_floor(&divisor, &run).unwrap();
    assert_eq!(exact, dividend);
    assert_eq!(zero, Integer::ZERO);
}

#[test]
fn floor_division_identities() {
    let mut generator = Generator::new(15);
    for _ in 0..CASES {
        check_floor_division(&mut generator, 5);
    }
}

#[test]
#[ignore = "slow sweep"]
fn floor_division_identities_many() {
    let mut generator = Generator::new(16);
    for _ in 0..MANY_CASES {
        check_floor_division(&mut generator, 12);
    }
}

#[test]
fn floor_division_rounds_toward_negative_infinity() {
    let run = run();
    let cases = [
        (7, 2, 3, 1),
        (-7, 2, -4, 1),
        (7, -2, -4, -1),
        (-7, -2, 3, -1),
        (6, -3, -2, 0),
    ];
    for (dividend, divisor, quotient, remainder) in cases {
        let result = integer(dividend)
            .divide_floor(&integer(divisor), &run)
            .unwrap();
        assert_eq!(
            result,
            (integer(quotient), integer(remainder)),
            "{dividend} / {divisor}"
        );
    }
    // The same rules on big values.
    let big = integer(1 << 100);
    let (quotient, remainder) = big.negate().divide_floor(&integer(3), &run).unwrap();
    assert_eq!(quotient.to_i128(), Some((-(1i128 << 100)).div_euclid(3)));
    assert_eq!(remainder.to_i128(), Some((-(1i128 << 100)).rem_euclid(3)));
    let (quotient, remainder) = big.divide_floor(&integer(-(1 << 70) - 1), &run).unwrap();
    assert_eq!(
        (quotient.to_i128(), remainder.to_i128()),
        (Some(-1 << 30), Some((1 << 100) - (1 << 100) - (1 << 30)))
    );
}

#[test]
fn division_needing_the_add_back_step() {
    // The 64-bit analogue of the Hacker's Delight case that makes the
    // quotient estimate one too large.
    let run = run();
    let dividend = from_limbs(false, &[0, 0, 1 << 63, (1 << 63) - 1]);
    let divisor = from_limbs(false, &[1, 0, 1 << 63]);
    let (quotient, remainder) = dividend.divide_floor(&divisor, &run).unwrap();
    assert_eq!(
        quotient.multiply(&divisor, &run).unwrap().add(&remainder),
        dividend
    );
    assert!(remainder >= Integer::ZERO && remainder < divisor);
    // From Python: the first estimate 2^64 - 1 is one too large.
    assert_eq!(quotient, from_limbs(false, &[u64::MAX - 1]));
    assert_eq!(remainder, from_limbs(false, &[2, u64::MAX, (1 << 63) - 1]));
}

#[test]
fn division_by_zero_is_an_error() {
    let run = run();
    assert_eq!(
        integer(5).divide_floor(&Integer::ZERO, &run),
        Err(ArithmeticError::DivisionByZero)
    );
    assert_eq!(
        integer(1 << 90).divide_floor(&Integer::ZERO, &run),
        Err(ArithmeticError::DivisionByZero)
    );
}

#[test]
fn known_big_product() {
    let run = run();
    let a = parse("123456789012345678901234567890");
    let b = parse("-987654321098765432109876543210");
    let expected = parse("-121932631137021795226185032733622923332237463801111263526900");
    assert_eq!(a.multiply(&b, &run).unwrap(), expected);
}

#[test]
fn big_multiply_stops_when_the_time_limit_has_passed() {
    let mut generator = Generator::new(17);
    let a = generator.integer_of_length(2000);
    let b = generator.integer_of_length(2000);
    let interrupt = a.multiply(&b, &expired_run()).unwrap_err();
    assert!(matches!(interrupt.kind, InterruptKind::TimeLimit { .. }));
    let interrupt = a.multiply_wide(&b, &expired_run()).unwrap_err();
    assert!(matches!(interrupt.kind, InterruptKind::TimeLimit { .. }));
    let interrupt = a
        .multiply_wide_high(&b, 64 * 1999, &expired_run())
        .unwrap_err();
    assert!(matches!(interrupt.kind, InterruptKind::TimeLimit { .. }));
    // Schoolbook-sized operands stop too.
    let c = generator.integer_of_length(20);
    let interrupt = a.multiply(&c, &expired_run()).unwrap_err();
    assert!(matches!(interrupt.kind, InterruptKind::TimeLimit { .. }));
}

#[test]
fn multiply_completes_while_the_fake_clock_stands_still() {
    let run = unexpired_run();
    let mut generator = Generator::new(18);
    let a = generator.integer_of_length(40);
    let b = generator.integer_of_length(40);
    assert_eq!(
        a.multiply(&b, &run).unwrap(),
        b.multiply(&a, &crate::support::run()).unwrap()
    );
}

#[test]
fn big_division_stops_when_the_time_limit_has_passed() {
    let mut generator = Generator::new(19);
    let a = generator.integer_of_length(400);
    let b = generator.integer_of_length(200);
    for error in [
        a.divide_floor(&b, &expired_run()).unwrap_err(),
        a.abs()
            .divide_floor_wide(&b.abs(), &expired_run())
            .unwrap_err(),
    ] {
        assert!(matches!(
            error,
            ArithmeticError::Interrupted(ref interrupt)
                if matches!(interrupt.kind, InterruptKind::TimeLimit { .. })
        ));
    }
}

#[test]
fn known_big_floor_division() {
    // Stored from Python: divmod(3**200 + 7, -(2**150 + 12345)).
    let run = run();
    let dividend = parse(
        "265613988875874769338781322035779626829233452653394495974574961739092490901302182994384699044008",
    );
    let divisor = parse("-1427247692705959881058285969449495136382758969");
    let (quotient, remainder) = dividend.divide_floor(&divisor, &run).unwrap();
    assert_eq!(
        quotient,
        parse("-186102237357476179396909148862230175011514491338159")
    );
    assert_eq!(
        remainder,
        parse("-148206393390330452465767882268533392470154063")
    );
}

#[test]
fn wide_products_match_reference_at_balanced_crossovers() {
    check_wide_products(&[
        (32, 32),
        (63, 32),
        (64, 32),
        (160, 159),
        (161, 160),
        (369, 360),
    ]);
}

#[test]
fn wide_lopsided_products_match_reference_at_the_first_block_crossover() {
    check_wide_products(&[(237, 160), (238, 160)]);
}

#[test]
fn wide_lopsided_products_match_reference_at_the_second_block_crossover() {
    check_wide_products(&[(319, 160), (320, 160)]);
}

#[test]
fn wide_lopsided_products_match_reference_between_block_crossovers() {
    check_wide_products(&[(354, 224)]);
}

#[test]
#[ignore = "slow: independent dense products around the FFT crossovers"]
fn wide_products_match_reference_at_fft_crossovers() {
    check_wide_products(&[
        (719, 719),
        (720, 720),
        (895, 895),
        (896, 896),
        (1080, 1080),
        (1152, 1152),
        (3300, 2200),
        (3301, 2200),
        (1663, 1663),
        (1664, 1664),
        (2100, 2000),
    ]);
}

fn check_wide_products(widths: &[(usize, usize)]) {
    // Even when linked to GMP, this run exercises the portable products.
    let run = unexpired_run();
    let mut generator = Generator::new(57);
    let mut operand = |len, negative| {
        let mut limbs: Vec<_> = (0..len).map(|_| generator.limb()).collect();
        *limbs.last_mut().unwrap() |= 1 << 63;
        Integer::from_sign_and_limbs(negative, limbs)
    };
    for &(na, nb) in widths {
        let a = operand(na, false);
        let b = operand(nb, true);
        assert_eq!(
            a.multiply_wide(&b, &run).unwrap(),
            a.multiply(&b, &run).unwrap()
        );
        assert_eq!(
            b.multiply_wide(&b, &run).unwrap(),
            b.multiply(&b, &run).unwrap()
        );
    }
}

#[test]
#[ignore = "slow: full exact products around the transform padding boundaries"]
fn wide_transform_products_preserve_sign_and_carries() {
    let run = unexpired_run();
    // Dense limbs maximize convolution coefficients. A non-full partner
    // tests the last coefficient and the carry into the most significant limb.
    for &(a, b) in &[
        (2799, 2799),
        (2800, 2800),
        (3200, 3199),
        (4650, 4651),
        (24577, 24576),
        (26_000, 26_001),
        (40_959, 40_959),
        (40_960, 40_960),
    ] {
        let left = Integer::ONE.shift_left(64 * a).subtract(&Integer::ONE);
        let right = Integer::ONE.shift_left(64 * b - 7).subtract(&integer(123));
        let expected = right.shift_left(64 * a).subtract(&right);
        assert_eq!(
            left.multiply_wide(&right.negate(), &run).unwrap(),
            expected.negate()
        );
        assert_eq!(
            left.multiply_wide(&left, &run).unwrap(),
            left.shift_left(64 * a).subtract(&left)
        );
    }
    let left = Integer::ONE.shift_left(64 * 3000).subtract(&Integer::ONE);
    assert!(matches!(
        left.multiply_wide(&left, &expired_run()).unwrap_err().kind,
        InterruptKind::TimeLimit { .. }
    ));
}

#[test]
fn wide_dense_and_sparse_products_preserve_exact_carries() {
    let run = run();
    // All-one limbs stress row carry propagation; the sparse partner yields
    // zero low halves after splitting and unequal signs at Toom's -1 point.
    let dense = Integer::ONE.shift_left(64 * 161).subtract(&Integer::ONE);
    let sparse = Integer::ONE.shift_left(64 * 160);
    assert_eq!(
        dense.multiply_wide(&sparse, &run).unwrap(),
        dense.shift_left(64 * 160)
    );
    assert_eq!(
        dense.multiply_wide(&dense, &run).unwrap(),
        dense.multiply(&dense, &run).unwrap()
    );
}

fn scaled_products_are_directed(rows: &[(usize, usize, u64)]) {
    let mut generator = Generator::new(10);
    let run = run();
    for &(len_a, len_b, shift) in rows {
        let a = from_limbs(
            false,
            &(0..len_a).map(|_| generator.next_u64()).collect::<Vec<_>>(),
        );
        let b = from_limbs(
            true,
            &(0..len_b).map(|_| generator.next_u64()).collect::<Vec<_>>(),
        );
        let exact = a.multiply(&b, &run).unwrap().abs();
        let estimate = a.multiply_wide_high(&b, shift, &run).unwrap();
        assert!(estimate.is_negative());
        let scaled = estimate.abs().shift_left(shift);
        assert!(scaled <= exact && exact < scaled.add(&Integer::ONE.shift_left(shift + 1)));
    }
}

#[test]
fn wide_scaled_products_are_directed_and_within_two_grid_units() {
    scaled_products_are_directed(&[(100, 98, 6208), (301, 298, 64 * 297 + 63)]);
}

#[test]
fn wider_scaled_products_are_directed_and_within_two_grid_units() {
    scaled_products_are_directed(&[(512, 920, 64 * 510 + 7)]);
}

#[test]
fn wide_floor_division_recovers_block_quotients_and_remainders() {
    let run = run();
    for width in [128, 131, 254] {
        let block = Integer::ONE.shift_left(64 * width);
        // Both the normalization shift and an almost-full high digit matter.
        let d = block.shift_right_toward_zero(7).add(&Integer::from_u64(7));
        let q = block.subtract(&Integer::ONE);
        let r = d.subtract(&Integer::ONE);
        let x = d.multiply(&q, &run).unwrap().add(&r);
        assert_eq!(x.divide_floor_wide(&d, &run).unwrap(), (q, r));
    }
}
