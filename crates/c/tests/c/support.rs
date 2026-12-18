use std::ffi::{CStr, c_char};

use cedar_c::*;
use cedar_test_support::RunningTest;

/// A workspace and a context on it, measured and freed at the end of the
/// test (the context first).
pub struct Session {
    pub workspace: *mut WorkspaceHandle,
    pub ctx: *mut Context,
    _test: RunningTest,
}

impl Session {
    pub fn new() -> Session {
        let test = cedar_test_support::start();
        cedar_use_cache(false);
        let mut workspace = std::ptr::null_mut();
        assert_eq!(unsafe { cedar_workspace_new(&mut workspace) }, OK);
        let mut ctx = std::ptr::null_mut();
        assert_eq!(unsafe { cedar_context_new(workspace, &mut ctx) }, OK);
        test.track_engine_memory(
            unsafe { &*workspace }
                .workspace
                .read()
                .unwrap()
                .workspace
                .engine_memory(),
        );
        Session {
            workspace,
            ctx,
            _test: test,
        }
    }

    pub fn symbol(&self, name: &str) -> u64 {
        let mut result = 0;
        let status = unsafe {
            cedar_symbol(
                self.ctx,
                name.as_ptr().cast(),
                name.len(),
                std::ptr::null(),
                &mut result,
            )
        };
        assert_eq!(status, OK, "{}", self.message());
        result
    }

    pub fn integer(&self, value: i64) -> u64 {
        let mut result = 0;
        assert_eq!(unsafe { cedar_integer(self.ctx, value, &mut result) }, OK);
        result
    }

    pub fn parse(&self, text: &str) -> u64 {
        let mut result = 0;
        let status = unsafe {
            cedar_parse(
                self.ctx,
                text.as_ptr().cast(),
                text.len(),
                std::ptr::null(),
                &mut result,
            )
        };
        assert_eq!(status, OK, "{}", self.message());
        result
    }

    /// The one-line form.
    pub fn text(&self, e: u64) -> String {
        let mut text = std::ptr::null_mut();
        let mut length = 0;
        let status =
            unsafe { cedar_to_text(self.ctx, e, std::ptr::null(), &mut text, &mut length) };
        assert_eq!(status, OK, "{}", self.message());
        take_text(text, length)
    }

    pub fn error(&self) -> *const ErrorRecord {
        unsafe { cedar_context_error(self.ctx) }
    }

    /// The last error's message, or "" after a success.
    pub fn message(&self) -> String {
        let pointer = unsafe { cedar_error_message(self.error(), std::ptr::null_mut()) };
        borrowed(pointer)
    }

    pub fn kind(&self) -> i32 {
        unsafe { cedar_error_kind(self.error()) }
    }
}

impl Drop for Session {
    fn drop(&mut self) {
        unsafe {
            cedar_context_free(self.ctx);
            cedar_workspace_free(self.workspace);
        }
    }
}

/// Text Cedar returned, checked (NUL-terminated, the stated length) and
/// freed.
pub fn take_text(text: *mut c_char, length: usize) -> String {
    assert!(!text.is_null());
    let owned = unsafe { CStr::from_ptr(text) }.to_str().unwrap().to_owned();
    assert_eq!(owned.len(), length);
    unsafe { cedar_text_free(text) };
    owned
}

/// A borrowed or static C string, or "" for null.
pub fn borrowed(pointer: *const c_char) -> String {
    if pointer.is_null() {
        return String::new();
    }
    unsafe { CStr::from_ptr(pointer) }
        .to_str()
        .unwrap()
        .to_owned()
}
