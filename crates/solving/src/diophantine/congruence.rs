//! Linear congruences, retaining only canonical representatives in [0,m).
//! No factoring of the modulus or nonlinear root search is needed.

use std::collections::BTreeSet;

use verin_kernel::{Ctx, Error, Expr, Integer, Truth};
use verin_number_theory::extended_gcd;

use super::{Lattice, Row};
use crate::{
    build, domain, polynomial,
    value::{self, Case},
};

const MAX_RESIDUES: usize = 2048;

pub(crate) fn solve(
    ctx: &Ctx<'_>,
    forms: &[Expr],
    vars: &[Expr],
    modulus: &Integer,
) -> Result<Option<Vec<Case>>, Error> {
    let mut rows = Vec::with_capacity(forms.len());
    for &form in forms {
        let Some(p) = polynomial::read(ctx, form, vars)? else {
            return Ok(None);
        };
        // Clearing a noninteger coefficient would change a congruence.
        let Some(row) = Row::read(ctx, &p, vars.len(), false)? else {
            return Ok(None);
        };
        rows.push(row);
    }
    let mut lattice = Lattice::new(vars.len());
    for row in &rows {
        if !lattice.congruence(ctx, row, modulus)? {
            return Ok(Some(value::always(ctx, value::empty_set(ctx)?)?));
        }
    }
    let Some(residues) = lattice.residues(ctx, modulus)? else {
        return Ok(None);
    };
    let mut members = Vec::with_capacity(residues.len());
    'candidate: for integers in residues {
        ctx.check()?;
        let mut values = Vec::with_capacity(integers.len());
        for (&var, n) in vars.iter().zip(integers) {
            let v = ctx.integer(n)?;
            match domain::admits(ctx, v, var)? {
                Truth::True => values.push(v),
                Truth::False => continue 'candidate,
                _ => return Ok(None),
            }
        }
        let replacements = vars
            .iter()
            .copied()
            .zip(values.iter().copied())
            .collect::<Vec<_>>();
        for &form in forms {
            let Some(at) = build::substitute(ctx, form, &replacements)? else {
                return Ok(None);
            };
            let Some(q) = build::rational_value(ctx, at)? else {
                return Ok(None);
            };
            if !q.is_integer() || !q.numerator().divide_floor(modulus, ctx.run())?.1.is_zero() {
                return Ok(None);
            }
        }
        members.push(value::element(ctx, &values)?);
    }
    Ok(Some(value::always(ctx, value::finite_set(ctx, &members)?)?))
}

impl Lattice {
    fn congruence(&mut self, ctx: &Ctx<'_>, row: &Row, modulus: &Integer) -> Result<bool, Error> {
        let run = ctx.run();
        let (a, rhs) = self.reduce(ctx, row)?;
        if a.is_zero() {
            return Ok(rhs.divide_floor(modulus, run)?.1.is_zero());
        }
        // Solve a*z₀ ≡ rhs mod m. Bézout gives one residue modulo m/g,
        // and every integer differing by a multiple of that step qualifies.
        let (g, s, _) = extended_gcd(&a, modulus, run)?;
        let (rhs_g, remainder) = rhs.divide_floor(&g, run)?;
        if !remainder.is_zero() {
            return Ok(false);
        }
        let step = modulus.divide_floor(&g, run)?.0;
        let shift = rhs_g.multiply(&s, run)?.divide_floor(&step, run)?.1;
        self.shift(ctx, &shift)?;
        for b in &mut self.basis[0] {
            *b = b.multiply(&step, run)?;
        }
        // Replacing a generator by its residue leaves the represented
        // set modulo m unchanged and avoids coefficient growth across rows.
        for v in std::iter::once(&mut self.origin).chain(&mut self.basis) {
            for n in v {
                *n = n.divide_floor(modulus, run)?.1;
            }
        }
        Ok(true)
    }

    fn residues(
        &self,
        ctx: &Ctx<'_>,
        modulus: &Integer,
    ) -> Result<Option<BTreeSet<Vec<Integer>>>, Error> {
        let origin = self
            .origin
            .iter()
            .map(|v| Ok(v.divide_floor(modulus, ctx.run())?.1))
            .collect::<Result<Vec<_>, Error>>()?;
        let mut points = BTreeSet::from([origin.clone()]);
        for generator in &self.basis {
            // Add cosets of the group already enumerated until the next
            // translate overlaps the original. The overlap is then exact.
            let mut translation = generator
                .iter()
                .map(|v| Ok(v.divide_floor(modulus, ctx.run())?.1))
                .collect::<Result<Vec<_>, Error>>()?;
            if translation.iter().all(Integer::is_zero) {
                continue;
            }
            let old = points.clone();
            while !old.contains(&sum_mod(ctx, &origin, &translation, modulus)?) {
                ctx.check()?;
                if points.len() + old.len() > MAX_RESIDUES {
                    return Ok(None);
                }
                for point in &old {
                    points.insert(sum_mod(ctx, point, &translation, modulus)?);
                }
                translation = sum_mod(ctx, &translation, generator, modulus)?;
            }
        }
        Ok(Some(points))
    }
}

fn sum_mod(
    ctx: &Ctx<'_>,
    a: &[Integer],
    b: &[Integer],
    m: &Integer,
) -> Result<Vec<Integer>, Error> {
    a.iter()
        .zip(b)
        .map(|(a, b)| Ok(a.add(b).divide_floor(m, ctx.run())?.1))
        .collect()
}
