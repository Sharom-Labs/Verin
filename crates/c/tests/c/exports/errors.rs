use cedar_c::*;

use crate::support::Session;

#[test]
fn accessors_accept_null() {
    let _test = cedar_test_support::start();
    let none = std::ptr::null();
    let mut length = 9;
    unsafe {
        assert_eq!(cedar_error_category(none), 0);
        assert_eq!(cedar_error_kind(none), 0);
        assert!(cedar_error_kind_name(none).is_null());
        assert!(cedar_error_message(none, &mut length).is_null());
        assert_eq!(length, 0);
        assert_eq!(cedar_error_suggestion_count(none), 0);
        assert_eq!(cedar_error_claim(none), 0);
        assert_eq!(cedar_error_counterexample(none), 0);
    }
}

#[test]
fn the_error_lasts_until_the_next_call() {
    let session = Session::new();
    let mut result = 0;
    unsafe {
        cedar_divide(
            session.ctx,
            session.integer(1),
            session.integer(0),
            &mut result,
        );
        assert_eq!(cedar_error_category(session.error()), MATHEMATICAL_ERROR);
        let mut length = 0;
        let message = cedar_error_message(session.error(), &mut length);
        assert!(!message.is_null() && length > 0);
        session.integer(1);
        assert!(session.error().is_null());
    }
}
