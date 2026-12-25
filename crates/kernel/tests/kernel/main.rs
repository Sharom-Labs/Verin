//! Kernel contract tests: public behavior only. One test binary; modules
//! mirror the kernel's concepts. They use a small test registry with toy
//! rules (real rules live in `verin-core-functions`).

mod support;

mod application;
mod assumed;
mod cache;
mod concurrency;
mod construction;
mod dispatch;
mod facts;
mod generations;
mod guards;
mod identity;
mod pending;
mod registry;
mod symbols;
