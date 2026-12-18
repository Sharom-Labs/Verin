//! The shared library C programs link (`libverin_c.dylib`/`.so`/`.dll`):
//! every function `verin-c` exports, re-exported so they are linked in.
//! See docs/design/c-api.md.

pub use verin_c_api::*;
