use crate::engine::Integer;
use verin_linear_algebra::exact::modular::{ModularMatrix, reduce};
use verin_number_theory::Modulus;

use super::integer_entries;

#[test]
fn rank_and_determinant_modulo_a_prime() {
    let _test = verin_test_support::start();
    let modulus = Modulus::new(7).unwrap();
    let full = ModularMatrix::reduce(2, 2, &integer_entries(&[1, 2, 3, 4]), &modulus);
    let reduction = reduce(&full, &modulus);
    assert_eq!(reduction.rank, 2);
    assert_eq!(reduction.determinant, 5); // -2 mod 7
    // det 7 vanishes modulo 7: the rank drops there, never above the rational rank.
    let drops = ModularMatrix::reduce(2, 2, &integer_entries(&[3, 1, 1, 5]), &modulus);
    assert_eq!(reduce(&drops, &modulus).rank, 1);
    let negative = ModularMatrix::reduce(1, 1, &[Integer::from_i64(-1)], &modulus);
    assert_eq!(negative.entries, [6]);
}
