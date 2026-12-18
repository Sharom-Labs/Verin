//! A replayable irreducibility witness for [`super::irreducible`]. Split a
//! good reduction by the Frobenius fixed space, then lift all factors one
//! base-p digit at a time. The verifier needs neither this search nor the
//! original factorization. Here (not beside the minimal polynomials that
//! record it) so the `factor` checker can search for one too.
use super::internal as polynomial_error;
use super::irreducible::{centered, modulus};
use verin_kernel::{Ctx, Error, Integer};
use verin_number_theory::{Modulus, is_prime_u64};
use verin_polynomials::{IntegerPolynomial as Poly, ModularPolynomial as Mod, PolynomialError};

fn split(ctx: &Ctx<'_>, f: &Mod) -> Result<Vec<Mod>, PolynomialError> {
    let run = ctx.run();
    let field = f.modulus();
    let p = field.value();
    let n = f.degree().unwrap();
    let mut x = Mod::variable(field);
    let mut k = p;
    let mut xp = Mod::constant(field, 1);
    while k > 0 {
        if k & 1 != 0 {
            xp = xp.multiply(&x, run)?.divide_with_remainder(f, run)?.1;
        }
        k >>= 1;
        if k > 0 {
            x = x.multiply(&x, run)?.divide_with_remainder(f, run)?.1;
        }
    }
    let mut col = Mod::constant(field, 1);
    let mut pivots = vec![None::<(Mod, Mod)>; n];
    let mut parts = vec![f.clone()];
    for i in 0..n {
        let mut basis = Mod::constant(field, 1).shift(i);
        let mut v = col.subtract(&basis)?;
        col = col.multiply(&xp, run)?.divide_with_remainder(f, run)?.1;
        while let Some(j) = v.degree() {
            let Some((row, change)) = &pivots[j] else {
                break;
            };
            let c = v.leading_coefficient();
            v = v.subtract(&row.scale(c))?;
            basis = basis.subtract(&change.scale(c))?;
        }
        if let Some(j) = v.degree() {
            let inv = field.inverse(v.leading_coefficient()).unwrap();
            pivots[j] = Some((v.scale(inv), basis.scale(inv)));
            continue;
        }
        if i == 0 {
            continue;
        }
        for a in 0..p {
            run.check()?;
            let shifted = basis.subtract(&Mod::constant(field, a))?;
            let mut next = vec![];
            for g in parts {
                let (common, rest, _) = g.gcd(&shifted, run)?;
                if common.degree() != Some(0) {
                    next.push(common);
                }
                if rest.degree() != Some(0) {
                    next.push(rest);
                }
            }
            parts = next;
        }
    }
    Ok(parts)
}

fn reduction(
    ctx: &Ctx<'_>,
    f: &Poly,
    max_prime: u64,
) -> Result<Option<(Mod, Vec<Mod>)>, PolynomialError> {
    let mut best = None;
    let mut good = 0;
    for p in (2..=max_prime).filter(|p| is_prime_u64(*p)) {
        ctx.run().check()?;
        let image = Mod::from_integer_polynomial(f, Modulus::new(p).unwrap());
        if image.degree() != f.degree()
            || image.gcd(&image.derivative(), ctx.run())?.0.degree() != Some(0)
        {
            continue;
        }
        let parts = split(ctx, &image.make_monic()?)?;
        good += 1;
        if best
            .as_ref()
            .is_none_or(|(_, old): &(Mod, Vec<Mod>)| old.len() > parts.len())
        {
            // With at most two parts, there are at most two proper
            // subsets to replay; another prime rarely saves work.
            if parts.len() <= 2 {
                return Ok(Some((image, parts)));
            }
            best = Some((image, parts));
        }
        if good >= 4 {
            break;
        }
    }
    Ok(best)
}

/// A prime and lifted monic factors modulo it, for an irreducible,
/// square-free, primitive `f` with a positive leading coefficient.
pub fn witness(ctx: &Ctx<'_>, f: &Poly) -> Result<(u64, Vec<Poly>), Error> {
    if f.degree() == Some(1) {
        return Ok((0, vec![]));
    }
    let (image, parts) = reduction(ctx, f, u64::MAX)
        .map_err(polynomial_error)?
        .ok_or_else(|| {
            Error::new(
                verin_kernel::ErrorKind::InsufficientEvidence,
                "no square-free modular image found",
            )
        })?;
    lift(ctx, f, image, parts)
}

pub(crate) fn bounded_witness(ctx: &Ctx<'_>, f: &Poly) -> Result<Option<(u64, Vec<Poly>)>, Error> {
    let Some((image, parts)) = reduction(ctx, f, 251).map_err(polynomial_error)? else {
        return Ok(None);
    };
    lift(ctx, f, image, parts).map(Some)
}

fn lift(ctx: &Ctx<'_>, f: &Poly, image: Mod, parts: Vec<Mod>) -> Result<(u64, Vec<Poly>), Error> {
    let run = ctx.run();
    let field = image.modulus();
    let p = field.value();
    let prime = Integer::from_u64(p);
    let target = modulus(f, field, run)?;
    let mut inverses = vec![];
    let mut lifted = vec![];
    for g in &parts {
        let h = image.divide_exact(g, run).map_err(polynomial_error)?;
        inverses.push(h.extended_gcd(g, run).map_err(polynomial_error)?.1);
        lifted.push(g.to_symmetric_integer_polynomial());
    }
    let mut m = prime.clone();
    while m < target {
        run.check()?;
        let mut product = Poly::constant(f.leading_coefficient());
        for g in &lifted {
            product = product.multiply(g, run)?;
        }
        let mut digits = Vec::new();
        for c in f.subtract(&product).coefficients() {
            digits.push(c.divide_floor(&m, run)?.0);
        }
        let error = Mod::from_integer_polynomial(&Poly::new(digits), field);
        for ((g, inv), u) in parts.iter().zip(&inverses).zip(&mut lifted) {
            let correction = error
                .multiply(inv, run)
                .and_then(|x| x.divide_with_remainder(g, run))
                .map_err(polynomial_error)?
                .1;
            *u = u.add(
                &correction
                    .to_symmetric_integer_polynomial()
                    .scale(&m, run)?,
            );
        }
        m = m.multiply(&prime, run)?;
    }
    for g in &mut lifted {
        *g = centered(g, &target, run)?;
    }
    Ok((p, lifted))
}
