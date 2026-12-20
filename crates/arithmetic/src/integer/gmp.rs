//! Optional GMP calls on borrowed little-endian unsigned magnitudes. Rust
//! still owns all buffers, normalization, sign handling and rounding.

use core::ffi::c_long;
use verin_execution::{Interrupt, Run};

use crate::magnitude::{self, checkpoint, trim, zeroed};

const MIN_LIMBS: usize = 128;
const MIN_DIVISION_STEPS: usize = 64;
// Bound the amount of work between cooperative cancellation checkpoints.
const MAX_LIMBS: usize = 8192;

type QuotientRemainder = (Vec<u64>, Vec<u64>);

unsafe extern "C" {
    fn __gmpn_mul(out: *mut u64, a: *const u64, n: c_long, b: *const u64, m: c_long) -> u64;
    fn __gmpn_tdiv_qr(
        q: *mut u64,
        r: *mut u64,
        qxn: c_long,
        a: *const u64,
        n: c_long,
        b: *const u64,
        m: c_long,
    );
}

fn native_allowed(run: Option<&Run>) -> bool {
    // Native scratch storage is not engine-accounted and cannot be checked
    // mid-call. Keep the portable checkpoints when there is any hard limit.
    run.is_none_or(|run| {
        let limits = run.limits();
        limits.time_limit.is_none()
            && limits.memory_limit.is_none()
            && limits.memory_limit_engine.is_none()
    })
}

pub(super) fn accepts_product(short: usize, long: usize, run: Option<&Run>) -> bool {
    short >= MIN_LIMBS && long <= MAX_LIMBS && native_allowed(run)
}

pub(super) fn multiply(a: &[u64], b: &[u64], run: Option<&Run>) -> Result<Vec<u64>, Interrupt> {
    let (long, short) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    if !accepts_product(short.len(), long.len(), run) {
        return magnitude::multiply(a, b, run);
    }
    checkpoint(run)?;
    let mut out = zeroed(long.len() + short.len());
    // SAFETY: The header ABI is checked at build time. `long` and `short`
    // have ordered positive lengths within c_long, and `out` is separate
    // writable storage for exactly their combined number of limbs.
    unsafe {
        __gmpn_mul(
            out.as_mut_ptr(),
            long.as_ptr(),
            long.len() as c_long,
            short.as_ptr(),
            short.len() as c_long,
        );
    }
    checkpoint(run)?;
    trim(&mut out);
    Ok(out)
}

pub(super) fn divide(
    a: &[u64],
    b: &[u64],
    run: Option<&Run>,
) -> Result<QuotientRemainder, Interrupt> {
    if b.len() < MIN_LIMBS
        || a.len() > MAX_LIMBS
        || a.len().saturating_sub(b.len()) < MIN_DIVISION_STEPS
        || !native_allowed(run)
    {
        return magnitude::divide(a, b, run);
    }
    checkpoint(run)?;
    let mut quotient = zeroed(a.len() - b.len() + 1);
    let mut remainder = zeroed(b.len());
    // SAFETY: The ABI and the lengths are bounded as for multiplication.
    // The divisor is normalized and nonzero by the magnitude contract;
    // the two disjoint output buffers hold nn-dn+1 and dn limbs. qxn is 0.
    unsafe {
        __gmpn_tdiv_qr(
            quotient.as_mut_ptr(),
            remainder.as_mut_ptr(),
            0,
            a.as_ptr(),
            a.len() as c_long,
            b.as_ptr(),
            b.len() as c_long,
        );
    }
    checkpoint(run)?;
    trim(&mut quotient);
    trim(&mut remainder);
    Ok((quotient, remainder))
}
