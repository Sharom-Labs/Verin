//! Only the compiled contract test links this private library. Reuse the
//! binding modules without adding proposals to the installed ABI.
include!("modules.rs");

#[allow(unsafe_code)]
#[path = "../tests/session/binding.rs"]
mod session_test;
