use verin_c::*;
use verin_test_support::thread_allocations;

use crate::support::Session;

#[test]
fn null_arguments_are_usage_errors() {
    let _test = verin_test_support::start();
    let mut ctx = std::ptr::null_mut();
    unsafe {
        assert_eq!(verin_workspace_new(std::ptr::null_mut()), USAGE_ERROR);
        assert_eq!(verin_context_new(std::ptr::null(), &mut ctx), USAGE_ERROR);
        assert!(ctx.is_null());
        assert_eq!(verin_integer(std::ptr::null(), 1, &mut 0), USAGE_ERROR);
        assert!(verin_context_error(std::ptr::null()).is_null());
    }
}

#[test]
fn a_workspace_lives_while_a_context_uses_it_and_its_handles_go_stale_after() {
    let session = Session::new();
    let x = session.symbol("x");
    let mut ctx = std::ptr::null_mut();
    unsafe {
        let mut workspace = std::ptr::null_mut();
        assert_eq!(verin_workspace_new(&mut workspace), OK);
        assert_eq!(verin_context_new(workspace, &mut ctx), OK);
        verin_workspace_free(workspace);
        // The context keeps its workspace alive.
        let mut y = 0;
        let name = "y";
        assert_eq!(
            verin_symbol(ctx, name.as_ptr().cast(), 1, std::ptr::null(), &mut y),
            OK
        );
        // A handle from another workspace is refused.
        let mut sum = 0;
        assert_eq!(verin_add(ctx, x, y, &mut sum), USAGE_ERROR);
        assert_eq!(verin_error_kind(verin_context_error(ctx)), 502);
        verin_context_free(ctx);
        // Its workspace is gone, so its handles are stale everywhere.
        assert_eq!(verin_add(session.ctx, y, y, &mut sum), USAGE_ERROR);
        let kind = session.kind();
        assert!(kind == 502 || kind == 503, "{kind}");
    }
}

/// Everything a program makes is freed again: run a full sequence twice
/// and check the second run allocates and frees the same bytes.
#[test]
fn freeing_everything_returns_every_byte() {
    let _test = verin_test_support::start();
    let sequence = || unsafe {
        let mut workspace = std::ptr::null_mut();
        verin_workspace_new(&mut workspace);
        let mut ctx = std::ptr::null_mut();
        verin_context_new(workspace, &mut ctx);
        let mut x = 0;
        verin_symbol(ctx, c"x".as_ptr(), NUL_TERMINATED, std::ptr::null(), &mut x);
        let mut text = std::ptr::null_mut();
        verin_to_text(ctx, x, std::ptr::null(), &mut text, std::ptr::null_mut());
        verin_text_free(text);
        let value = verin_value_new_expression(x);
        let mut bytes = std::ptr::null_mut();
        let mut length = 0;
        verin_value_serialize(ctx, value, &mut bytes, &mut length);
        verin_bytes_free(bytes);
        verin_value_free(value);
        // A failed call leaves an error in the context, freed with it.
        verin_integer_to_int64(ctx, x, &mut 0);
        verin_context_free(ctx);
        verin_workspace_free(workspace);
    };
    sequence();
    let live = thread_allocations().live_bytes;
    sequence();
    assert_eq!(thread_allocations().live_bytes, live);
}
