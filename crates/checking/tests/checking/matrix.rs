//! Dense checker contracts, independent of the construction algorithms.
use cedar_checking::core::gaussian::Gaussian as G;
use cedar_checking::core::matrix::{PointMatrix, row_reduce};
use cedar_execution::Run;

fn dense(columns: usize, entries: Vec<G>) -> PointMatrix {
    PointMatrix {
        rows: entries.len() / columns,
        columns,
        entries,
    }
}

#[test]
fn imaginary_pivot_swap_changes_the_sign_without_conjugating() {
    let test = cedar_test_support::start();
    let run = Run::unlimited();
    // [0 1; i 1] has determinant -i and inverse [i -i; 1 0].
    let a = dense(2, vec![G::ZERO, G::ONE, G::UNIT, G::ONE]);
    let inverse = dense(2, vec![G::UNIT, G::UNIT.negate(), G::ONE, G::ZERO]);
    assert!(a.check_power(1, true, &inverse, &run).unwrap());
    assert!(!a.check_power(1, false, &inverse, &run).unwrap());
    assert_eq!(row_reduce(a, &run).unwrap().determinant, G::UNIT.negate());
    test.finish();
}

#[test]
fn skipped_columns_preserve_free_coordinates_and_terminal_zero_rows() {
    let test = cedar_test_support::start();
    let a = dense(
        4,
        [0, 0, 0, 2, 0, 1, 3, 4, 0, 2, 6, 8]
            .map(G::from_i64)
            .to_vec(),
    );
    let result = row_reduce(a, &Run::unlimited()).unwrap();
    assert_eq!(result.pivots, [1, 3]);
    assert_eq!(
        result.reduced.entries,
        [0, 1, 3, 0, 0, 0, 0, 1, 0, 0, 0, 0].map(G::from_i64)
    );
    test.finish();
}
