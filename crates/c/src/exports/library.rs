//! Version queries, status names, the disk cache switch, freeing text and
//! bytes, and the live-object count.

use std::ffi::{CString, c_char};
use std::sync::OnceLock;

use crate::status::{self, Status};
use crate::{live, raw};

/// The ABI version this library implements: `CEDAR_ABI_VERSION` in the
/// header it was built with. A program checks
/// `cedar_abi_version() == CEDAR_ABI_VERSION` at startup.
pub const ABI_VERSION: u32 = 1;

/// The engine version, such as `"0.1.0"`: a static string.
#[unsafe(no_mangle)]
pub extern "C" fn cedar_version() -> *const c_char {
    static VERSION: OnceLock<CString> = OnceLock::new();
    VERSION
        .get_or_init(|| CString::new(cedar_storage::ENGINE_VERSION).unwrap_or_default())
        .as_ptr()
}

#[unsafe(no_mangle)]
pub extern "C" fn cedar_abi_version() -> u32 {
    ABI_VERSION
}

/// The name of a status (`"UsageError"`), or null for a number that is not
/// one: a static string.
#[unsafe(no_mangle)]
pub extern "C" fn cedar_status_name(status: Status) -> *const c_char {
    status::status_name(status).map_or(std::ptr::null(), |name| name.as_ptr())
}

/// How many objects the program holds and has not freed: workspaces,
/// contexts, values, text, and bytes. 0 once everything is freed.
#[unsafe(no_mangle)]
pub extern "C" fn cedar_live_objects() -> u64 {
    live::count()
}

/// Turns the disk cache on or off for the whole process, as Python's
/// `use_cache`. The environment's `CEDAR_CACHE=off` still wins.
#[unsafe(no_mangle)]
pub extern "C" fn cedar_use_cache(enabled: bool) {
    let _ = crate::panics::catch(|| cedar_storage::process_cache().set_enabled(enabled));
}

/// Frees text Cedar returned; null is ignored.
///
/// # Safety
///
/// `text` is null or text from Cedar not yet freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn cedar_text_free(text: *mut c_char) {
    // SAFETY: Cedar's text is a buffer from `raw::buffer`, per the contract.
    unsafe { raw::free_buffer(text.cast()) }
}

/// Frees bytes Cedar returned; null is ignored.
///
/// # Safety
///
/// `bytes` is null or bytes from Cedar not yet freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn cedar_bytes_free(bytes: *mut u8) {
    // SAFETY: Cedar's bytes are a buffer from `raw::buffer`, per the contract.
    unsafe { raw::free_buffer(bytes) }
}

/// Text for C: a Cedar buffer (NUL-terminated) and its length.
pub(crate) fn text_buffer(text: &str) -> (*mut c_char, usize) {
    (raw::buffer(text.as_bytes()).cast(), text.len())
}
