use verin_c::*;

use crate::support::Session;

#[test]
fn symbols_numbers_and_arithmetic() {
    let session = Session::new();
    let x = session.symbol("x");
    let two = session.integer(2);
    assert_eq!(session.symbol("x"), x, "one name is one symbol");
    let mut result = 0;
    unsafe {
        assert_eq!(verin_add(session.ctx, x, two, &mut result), OK);
        assert_eq!(result, session.parse("x + 2"));
        assert_eq!(verin_subtract(session.ctx, x, two, &mut result), OK);
        assert_eq!(result, session.parse("x - 2"));
        assert_eq!(verin_multiply(session.ctx, x, two, &mut result), OK);
        assert_eq!(result, session.parse("2*x"));
        assert_eq!(verin_divide(session.ctx, x, two, &mut result), OK);
        assert_eq!(result, session.parse("x/2"));
        assert_eq!(verin_power(session.ctx, x, two, &mut result), OK);
        assert_eq!(result, session.parse("x^2"));
        assert_eq!(verin_negate(session.ctx, x, &mut result), OK);
        assert_eq!(result, session.parse("-x"));
        assert_eq!(verin_rational(session.ctx, 6, -4, &mut result), OK);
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
            verin_integer_from_text(session.ctx, text.as_ptr().cast(), text.len(), &mut big),
            OK
        );
        assert_eq!(session.text(big), text);
        assert_eq!(
            verin_integer_to_int64(session.ctx, big, &mut small),
            USAGE_ERROR
        );
        assert_eq!(session.kind(), 506);
        assert_eq!(
            verin_integer_to_int64(session.ctx, session.integer(-7), &mut small),
            OK
        );
        assert_eq!(small, -7);
        let bad = "12x";
        assert_eq!(
            verin_integer_from_text(session.ctx, bad.as_ptr().cast(), bad.len(), &mut big),
            USAGE_ERROR
        );
        assert_eq!(big, 0, "a failed call clears its result");
    }
}

#[test]
fn a_symbol_in_a_domain() {
    let session = Session::new();
    let reals = session.parse("Reals");
    let mut options = std::mem::MaybeUninit::<verin_symbol_options>::uninit();
    let mut t = 0;
    unsafe {
        verin_symbol_options_init(options.as_mut_ptr());
        let mut options = options.assume_init();
        assert_eq!(options.size, size_of::<verin_symbol_options>());
        options.domain = reals;
        assert_eq!(
            verin_symbol(session.ctx, c"t".as_ptr(), NUL_TERMINATED, &options, &mut t),
            OK
        );
        // The same name with another domain is a conflict.
        assert_eq!(
            verin_symbol(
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
            verin_construct(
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
            verin_construct(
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
        let status = verin_divide(
            session.ctx,
            session.integer(1),
            session.integer(0),
            &mut result,
        );
        assert_eq!(status, MATHEMATICAL_ERROR);
        assert_eq!(
            verin_rational(session.ctx, 1, 0, &mut result),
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
        let status = verin_symbol(
            session.ctx,
            invalid.as_ptr().cast(),
            2,
            std::ptr::null(),
            &mut result,
        );
        assert_eq!(status, USAGE_ERROR);
        assert_eq!(
            crate::support::borrowed(verin_error_parameter(session.error(), std::ptr::null_mut())),
            "name"
        );
        let status = verin_symbol(
            session.ctx,
            std::ptr::null(),
            3,
            std::ptr::null(),
            &mut result,
        );
        assert_eq!(status, USAGE_ERROR);
        let status = verin_add(
            session.ctx,
            session.integer(1),
            session.integer(2),
            std::ptr::null_mut(),
        );
        assert_eq!(status, USAGE_ERROR);
        assert_eq!(verin_add(session.ctx, 0, 0, &mut result), USAGE_ERROR);
    }
}

#[test]
fn elementary_lookup_suggests_native_spelling_and_typed_angle_takes_x_first() {
    let session = Session::new();
    let x = session.integer(-1);
    let y = session.integer(1);
    let mut result = 0;
    unsafe {
        assert_eq!(
            verin_arctan_xy(session.ctx, x, y, std::ptr::null(), &mut result),
            OK
        );
        assert_eq!(result, session.parse("3*pi/4"));
        for (name, expected) in [
            ("asin", "arcsin"),
            ("arcsinh", "arsinh"),
            ("atan2", "arctan(x=…, y=…)"),
            ("arctan2", "arctan(x=…, y=…)"),
        ] {
            let arguments = [x, y];
            assert_eq!(
                verin_construct(
                    session.ctx,
                    name.as_ptr().cast(),
                    name.len(),
                    arguments.as_ptr(),
                    2,
                    &mut result
                ),
                USAGE_ERROR
            );
            let error = session.error();
            assert_eq!(verin_error_suggestion_count(error), 1);
            assert_eq!(
                crate::support::borrowed(verin_error_suggestion(error, 0, std::ptr::null_mut())),
                expected
            );
        }
    }
}

#[test]
fn geometry_operators_keep_the_affine_distinction() {
    let session = Session::new();
    let p = session.parse("Point(1, 2, 3)");
    let q = session.parse("Point(2, 4, 6)");
    let displacement = session.parse("Vector(1, 2, 3)");
    let mut result = 0;
    unsafe {
        assert_eq!(verin_subtract(session.ctx, q, p, &mut result), OK);
        assert_eq!(result, displacement);
        assert_eq!(verin_add(session.ctx, p, displacement, &mut result), OK);
        assert_eq!(result, q);
        assert_eq!(verin_add(session.ctx, p, q, &mut result), USAGE_ERROR);
    }
}
