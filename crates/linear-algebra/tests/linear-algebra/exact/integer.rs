use crate::engine::Integer;
use cedar_linear_algebra::exact::integer::determinant;

use super::{integer_entries, run};

#[test]
fn bareiss_determinants() {
    let _test = cedar_test_support::start();
    let run = run();
    assert_eq!(determinant(0, vec![], &run).unwrap(), Integer::ONE);
    assert_eq!(
        determinant(1, integer_entries(&[-7]), &run).unwrap(),
        Integer::from_i64(-7)
    );
    assert_eq!(
        determinant(2, integer_entries(&[1, 2, 3, 4]), &run).unwrap(),
        Integer::from_i64(-2)
    );
    // Needs a row swap at the first step.
    assert_eq!(
        determinant(3, integer_entries(&[0, 2, 1, 1, 1, 1, 2, 0, 3]), &run).unwrap(),
        Integer::from_i64(-4)
    );
    assert_eq!(
        determinant(3, integer_entries(&[1, 2, 3, 4, 5, 6, 7, 8, 9]), &run).unwrap(),
        Integer::ZERO
    );
}

#[test]
fn bareiss_stays_exact_on_large_entries() {
    let _test = cedar_test_support::start();
    let run = run();
    // det [[a, b], [c, d]] with entries near 2^62.
    let big = 1i64 << 62;
    let value = determinant(2, integer_entries(&[big, 3, 5, big]), &run).unwrap();
    let expected = Integer::from_i128((big as i128) * (big as i128) - 15);
    assert_eq!(value, expected);
}
