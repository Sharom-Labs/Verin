use verin_c::*;

use crate::support::borrowed;

#[test]
fn versions_and_status_names() {
    let _test = verin_test_support::start();
    assert_eq!(verin_abi_version(), 1);
    assert_eq!(borrowed(verin_version()), env!("CARGO_PKG_VERSION"));
    assert_eq!(borrowed(verin_status_name(OK)), "Ok");
    assert_eq!(
        borrowed(verin_status_name(MATHEMATICAL_ERROR)),
        "MathematicalError"
    );
    assert_eq!(borrowed(verin_status_name(INTERNAL_ERROR)), "InternalError");
    assert_eq!(borrowed(verin_status_name(INCOMPLETE)), "Incomplete");
    assert!(verin_status_name(8).is_null());
}

#[test]
fn freeing_null_does_nothing() {
    let _test = verin_test_support::start();
    unsafe {
        verin_text_free(std::ptr::null_mut());
        verin_bytes_free(std::ptr::null_mut());
        verin_value_free(std::ptr::null_mut());
        verin_context_free(std::ptr::null_mut());
        verin_workspace_free(std::ptr::null_mut());
    }
}
