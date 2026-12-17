use cedar_c::*;

use crate::support::borrowed;

#[test]
fn versions_and_status_names() {
    let _test = cedar_test_support::start();
    assert_eq!(cedar_abi_version(), 1);
    assert_eq!(borrowed(cedar_version()), env!("CARGO_PKG_VERSION"));
    assert_eq!(borrowed(cedar_status_name(OK)), "Ok");
    assert_eq!(
        borrowed(cedar_status_name(MATHEMATICAL_ERROR)),
        "MathematicalError"
    );
    assert_eq!(borrowed(cedar_status_name(INTERNAL_ERROR)), "InternalError");
    assert!(cedar_status_name(7).is_null());
}

#[test]
fn freeing_null_does_nothing() {
    let _test = cedar_test_support::start();
    unsafe {
        cedar_text_free(std::ptr::null_mut());
        cedar_bytes_free(std::ptr::null_mut());
        cedar_value_free(std::ptr::null_mut());
        cedar_context_free(std::ptr::null_mut());
        cedar_workspace_free(std::ptr::null_mut());
    }
}
