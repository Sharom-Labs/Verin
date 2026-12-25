//! Shared by the polynomial core and its dense adapters. Keep this private:
//! the workspace policy is not a promise about which degrees are supported.

// A million coefficients already cost tens of MiB per working copy.
pub(crate) const MAX_SLOTS: usize = 1 << 20;
