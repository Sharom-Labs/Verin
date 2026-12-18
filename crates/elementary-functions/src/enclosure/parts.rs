//! Arithmetic kernels shared by the complex component hooks.
use super::intervals::{Result, clamp_nonnegative, root};
use verin_arithmetic::{ArithmeticError, Ball};
use verin_execution::Run;

pub(crate) fn magnitude(x: &Ball, y: &Ball, bits: u64, run: &Run) -> Result<Ball> {
    let working = bits + 8;
    let real = x.multiply(x, working, run)?;
    let imaginary = y.multiply(y, working, run)?;
    let square = clamp_nonnegative(real.add(&imaginary, working)?)?;
    root(&square, bits, run)
}

pub(crate) fn sign(x: &Ball, y: &Ball, bits: u64, run: &Run) -> Result<(Ball, Ball)> {
    let length = magnitude(x, y, bits + 8, run)?;
    if length.contains_zero() {
        return Err(ArithmeticError::NotDetermined);
    }
    Ok((x.divide(&length, bits, run)?, y.divide(&length, bits, run)?))
}
