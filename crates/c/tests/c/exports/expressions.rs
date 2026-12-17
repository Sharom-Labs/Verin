use cedar_c::*;

use crate::support::Session;

#[test]
fn symbols_numbers_and_arithmetic() {
    let session = Session::new();
    let x = session.symbol("x");
    let two = session.integer(2);
    assert_eq!(session.symbol("x"), x, "one name is one symbol");
    let mut result = 0;
    unsafe {
        assert_eq!(cedar_add(session.ctx, x, two, &mut result), OK);
        assert_eq!(result, session.parse("x + 2"));
        assert_eq!(cedar_subtract(session.ctx, x, two, &mut result), OK);
        assert_eq!(result, session.parse("x - 2"));
        assert_eq!(cedar_multiply(session.ctx, x, two, &mut result), OK);
        assert_eq!(result, session.parse("2*x"));
        assert_eq!(cedar_divide(session.ctx, x, two, &mut result), OK);
        assert_eq!(result, session.parse("x/2"));
        assert_eq!(cedar_power(session.ctx, x, two, &mut result), OK);
        assert_eq!(result, session.parse("x^2"));
        assert_eq!(cedar_negate(session.ctx, x, &mut result), OK);
        assert_eq!(result, session.parse("-x"));
        assert_eq!(cedar_rational(session.ctx, 6, -4, &mut result), OK);
        assert_eq!(result, session.parse("-3/2"));
    }
}

#[test]
fn integers_of_any_size_and_back() {
    let session = Session::new();
    let text = "-123456789012345678901234567890";
    let mut big = 0;
    let mut small = 0;
    unsafe {
        assert_eq!(
            cedar_integer_from_text(session.ctx, text.as_ptr().cast(), text.len(), &mut big),
            OK
        );
        assert_eq!(session.text(big), text);
        assert_eq!(
            cedar_integer_to_int64(session.ctx, big, &mut small),
            USAGE_ERROR
        );
        assert_eq!(session.kind(), 506);
        assert_eq!(
            cedar_integer_to_int64(session.ctx, session.integer(-7), &mut small),
            OK
        );
        assert_eq!(small, -7);
        let bad = "12x";
        assert_eq!(
            cedar_integer_from_text(session.ctx, bad.as_ptr().cast(), bad.len(), &mut big),
            USAGE_ERROR
        );
        assert_eq!(big, 0, "a failed call clears its result");
    }
}

#[test]
fn a_symbol_in_a_domain() {
    let session = Session::new();
    let reals = session.parse("Reals");
    let mut options = std::mem::MaybeUninit::<cedar_symbol_options>::uninit();
    let mut t = 0;
    unsafe {
        cedar_symbol_options_init(options.as_mut_ptr());
        let mut options = options.assume_init();
        assert_eq!(options.size, size_of::<cedar_symbol_options>());
        options.domain = reals;
        assert_eq!(
            cedar_symbol(session.ctx, c"t".as_ptr(), NUL_TERMINATED, &options, &mut t),
            OK
        );
        // The same name with another domain is a conflict.
        assert_eq!(
            cedar_symbol(
                session.ctx,
                c"t".as_ptr(),
                NUL_TERMINATED,
                std::ptr::null(),
                &mut t
            ),
            USAGE_ERROR
        );
        assert_eq!(session.kind(), 501);
    }
}

#[test]
fn functions_by_name_through_construction() {
    let session = Session::new();
    let zero = session.integer(0);
    let mut result = 0;
    unsafe {
        let name = "sin";
        assert_eq!(
            cedar_construct(
                session.ctx,
                name.as_ptr().cast(),
                name.len(),
                &zero,
                1,
                &mut result
            ),
            OK
        );
        assert_eq!(result, zero);
        let name = "sine";
        assert_eq!(
            cedar_construct(
                session.ctx,
                name.as_ptr().cast(),
                name.len(),
                &zero,
                1,
                &mut result
            ),
            USAGE_ERROR
        );
        assert_eq!(session.kind(), 507);
    }
}

#[test]
fn division_by_zero_is_undefined() {
    let session = Session::new();
    let mut result = 0;
    unsafe {
        let status = cedar_divide(
            session.ctx,
            session.integer(1),
            session.integer(0),
            &mut result,
        );
        assert_eq!(status, MATHEMATICAL_ERROR);
        assert_eq!(
            cedar_rational(session.ctx, 1, 0, &mut result),
            MATHEMATICAL_ERROR
        );
    }
    assert_eq!(session.kind(), 101);
    assert!(!session.message().is_empty());
}

#[test]
fn bad_text_and_null_outputs_are_usage_errors() {
    let session = Session::new();
    let invalid = [0x66u8, 0xff];
    let mut result = 0;
    unsafe {
        let status = cedar_symbol(
            session.ctx,
            invalid.as_ptr().cast(),
            2,
            std::ptr::null(),
            &mut result,
        );
        assert_eq!(status, USAGE_ERROR);
        assert_eq!(
            crate::support::borrowed(cedar_error_parameter(session.error(), std::ptr::null_mut())),
            "name"
        );
        let status = cedar_symbol(
            session.ctx,
            std::ptr::null(),
            3,
            std::ptr::null(),
            &mut result,
        );
        assert_eq!(status, USAGE_ERROR);
        let status = cedar_add(
            session.ctx,
            session.integer(1),
            session.integer(2),
            std::ptr::null_mut(),
        );
        assert_eq!(status, USAGE_ERROR);
        assert_eq!(cedar_add(session.ctx, 0, 0, &mut result), USAGE_ERROR);
    }
}
