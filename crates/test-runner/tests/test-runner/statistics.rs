use cedar_test_runner::statistics::{median, median_f64};
use cedar_test_support::start;

#[test]
fn integer_medians_take_the_lower_middle() {
    let _test = start();
    assert_eq!(median(&[]), None);
    assert_eq!(median(&[7]), Some(7));
    assert_eq!(median(&[9, 1, 5]), Some(5));
    assert_eq!(median(&[4, 1, 3, 2]), Some(2));
}

#[test]
fn float_medians_average_the_middles_and_skip_nan() {
    let _test = start();
    assert_eq!(median_f64(&[]), None);
    assert_eq!(median_f64(&[1.0, f64::NAN, 3.0]), Some(2.0));
    assert_eq!(median_f64(&[3.0, 1.0, 2.0]), Some(2.0));
}
