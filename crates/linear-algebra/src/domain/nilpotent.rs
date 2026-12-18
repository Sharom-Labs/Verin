//! Where a matrix over the entry domain is nilpotent: where every
//! characteristic coefficient `c_1, ..., c_n` vanishes.

use verin_kernel::{Ctx, Error, Expr};

use super::berkowitz::characteristic_coefficients;
use super::{Reach, read_matrix};
use crate::matrix::Dense;

/// Where the coefficients vanish.
pub(crate) enum Vanishing {
    /// Nowhere: a coefficient is a nonzero number, or (over `ℚ[x]`) they
    /// have no common root.
    Never,
    /// Exactly where every one of these is zero (none: everywhere).
    Where(Vec<Expr>),
}

/// For `A = N / d`, the coefficients of `det(x·I − N)` (`c_k` scaled by
/// `d^k`, which does not move its zeros); `None` outside the domain.
pub(crate) fn vanishing(ctx: &Ctx<'_>, dense: &Dense) -> Result<Option<Vanishing>, Error> {
    let n = dense.rows;
    let Some(read) = read_matrix(ctx, n, n, &dense.entries, Reach::Products)? else {
        return Ok(None);
    };
    let (mut domain, entries, _) = read.whole(ctx)?;
    let coefficients = characteristic_coefficients(&mut domain.arithmetic, n, &entries)?;
    let mut remaining = Vec::with_capacity(n);
    for coefficient in coefficients.into_iter().skip(1) {
        if coefficient.is_zero() {
            continue;
        }
        if coefficient.constant_value().is_some() {
            return Ok(Some(Vanishing::Never));
        }
        remaining.push(coefficient);
    }
    if domain.is_univariate_rational() && !remaining.is_empty() {
        return Ok(Some(match domain.common_divisor(ctx, &remaining)? {
            None => Vanishing::Never,
            Some(divisor) => Vanishing::Where(vec![divisor]),
        }));
    }
    let mut written = Vec::with_capacity(remaining.len());
    for coefficient in &remaining {
        // Without its content, which does not move its zeros either.
        let content = domain.arithmetic.content(coefficient)?.to_integer();
        written.push(domain.expression(ctx, coefficient, &content)?);
    }
    Ok(Some(Vanishing::Where(written)))
}
