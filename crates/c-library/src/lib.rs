//! The shared library C programs link (`libcedar_c.dylib`/`.so`/`.dll`):
//! every function `cedar-c` exports, re-exported so they are linked in.
//! See docs/design/c-api.md.

pub use cedar_c_api::*;
