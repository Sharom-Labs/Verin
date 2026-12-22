//! Principal complex arithmetic–geometric mean on the parameter slit plane.

use super::{
    ArithmeticError, Complex, Dyadic, Error, Kind, Run, add, exact, lower, negate, negative, norm,
    pi_ball, positive, product, real, scale, scaled, widened,
};
use crate::enclosure::{gamma::quotient, square_root::square_root};

/// Principal complete K and E for a box off [1,∞). Start with a=1 and
/// b=sqrt(1-m), then use the square root with positive real part. For
/// Re(a),Re(b) >= R > 0, the same bound holds for both next iterates:
/// Re(sqrt(ab))² = (|a||b| + Re(a)Re(b) - Im(a)Im(b))/2 >= Re(a)Re(b).
pub(super) fn enclose(kind: Kind, m: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    let w = bits + 40;
    let mut a = real(1);
    let half = scale(&exact(Dyadic::ONE), -1)?;
    let radicand = add(&a, &negate(m), w)?;
    if !positive(&radicand.real)?
        && !positive(&radicand.imaginary)?
        && !negative(&radicand.imaginary)?
    {
        return Err(ArithmeticError::NotDetermined.into());
    }
    let mut b = square_root(&radicand, w, run)?;
    let r = lower(&b.real)?.min(Dyadic::ONE);
    if r.signum() <= 0 {
        return Err(ArithmeticError::NotDetermined.into());
    }
    let second = matches!(kind, Kind::Second);
    let target = r.multiply_by_power_of_two(-(bits as i64) - 12)?;
    let mut factor = add(&a, &negate(&scaled(m, &half, w, run)?), w)?;
    for j in 0..32 {
        run.check()?;
        let c = scaled(&add(&a, &negate(&b), w)?, &half, w, run)?;
        let radius = norm(&c)?;
        if radius <= target {
            // c_next = c²/[2(a_next+b_next)], so |c_next|≤|c|²/(4R).
            // The remaining changes to a sum to at most 2|c|; the
            // remaining weighted squares to at most 2^(j+1)|c|².
            let mean = widened(a, &radius.multiply_by_power_of_two(1)?, false)?;
            let half_pi = Complex::real(scale(&pi_ball(w, run)?, -1)?);
            let k = quotient(&half_pi, &mean, w, run)?;
            if !second {
                return Ok(k);
            }
            let error = radius
                .multiply(&radius, run)?
                .multiply_by_power_of_two(j + 1)?;
            return product(&k, &widened(factor, &error, false)?, w, run);
        }
        if second {
            let square = product(&c, &c, w, run)?;
            factor = add(
                &factor,
                &negate(&scaled(&square, &exact(Dyadic::power_of_two(j)), w, run)?),
                w,
            )?;
        }
        let next_a = scaled(&add(&a, &b, w)?, &half, w, run)?;
        b = square_root(&product(&a, &b, w, run)?, w, run)?;
        a = next_a;
    }
    Err(ArithmeticError::NotDetermined.into())
}
