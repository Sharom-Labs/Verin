mod apart;

mod cancel;
mod degree;
mod expand;
mod factor;
mod gcd;
pub mod groebner;
mod resultant;
mod together;

use verin_kernel::{Error, ErrorKind};

pub fn is_not_polynomial<T>(result: Result<T, Error>) -> bool {
    matches!(
        result,
        Err(Error {
            kind: ErrorKind::NotPolynomial,
            ..
        })
    )
}
