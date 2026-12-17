use cedar_c::*;

use crate::support::{Session, take_text};

#[test]
fn values_hold_each_kind_and_read_back() {
    let _test = cedar_test_support::start();
    unsafe {
        let flag = cedar_value_new_bool(true);
        let truth = cedar_value_new_truth(2);
        let small = cedar_value_new_integer(-5);
        let nothing = cedar_value_new_nothing();
        assert!(cedar_value_new_truth(3).is_null());
        let mut big = std::ptr::null_mut();
        let digits = "340282366920938463463374607431768211456";
        assert_eq!(
            cedar_value_new_integer_from_text(digits.as_ptr().cast(), digits.len(), &mut big),
            OK
        );
        let mut text = std::ptr::null_mut();
        assert_eq!(
            cedar_value_new_text(c"héllo".as_ptr(), NUL_TERMINATED, &mut text),
            OK
        );

        assert_eq!(cedar_value_kind(flag), 2);
        assert_eq!(cedar_value_kind(truth), 3);
        assert_eq!(cedar_value_kind(small), 4);
        assert_eq!(cedar_value_kind(text), 5);
        assert_eq!(cedar_value_kind(nothing), 8);
        assert_eq!(cedar_value_kind(std::ptr::null()), 0);

        let mut read_flag = false;
        assert_eq!(cedar_value_bool(flag, &mut read_flag), OK);
        assert!(read_flag);
        let mut read_truth = 0;
        assert_eq!(cedar_value_truth(truth, &mut read_truth), OK);
        assert_eq!(read_truth, 2);
        let mut read_integer = 0;
        assert_eq!(cedar_value_integer(small, &mut read_integer), OK);
        assert_eq!(read_integer, -5);
        assert_eq!(cedar_value_integer(big, &mut read_integer), USAGE_ERROR);
        assert_eq!(cedar_value_bool(small, &mut read_flag), USAGE_ERROR);

        let mut out = std::ptr::null_mut();
        let mut length = 0;
        assert_eq!(cedar_value_text(big, &mut out, &mut length), OK);
        assert_eq!(take_text(out, length), digits);
        assert_eq!(cedar_value_text(text, &mut out, &mut length), OK);
        assert_eq!(take_text(out, length), "héllo");

        let items = [flag as *const _, small as *const _, text as *const _];
        let mut list = std::ptr::null_mut();
        assert_eq!(cedar_value_new_list(items.as_ptr(), 3, &mut list), OK);
        assert_eq!(cedar_value_list_length(list), 3);
        assert_eq!(cedar_value_kind(cedar_value_list_item(list, 1)), 4);
        assert!(cedar_value_list_item(list, 3).is_null());
        let with_null = [flag as *const _, std::ptr::null()];
        let mut failed = std::ptr::null_mut();
        assert_eq!(
            cedar_value_new_list(with_null.as_ptr(), 2, &mut failed),
            USAGE_ERROR
        );

        for value in [flag, truth, small, nothing, big, text, list] {
            cedar_value_free(value);
        }
    }
}

#[test]
fn an_expression_value() {
    let session = Session::new();
    let x = session.symbol("x");
    unsafe {
        let value = cedar_value_new_expression(x);
        assert_eq!(cedar_value_kind(value), 1);
        let mut read = 0;
        assert_eq!(cedar_value_expression(value, &mut read), OK);
        assert_eq!(read, x);
        cedar_value_free(value);
    }
}
