//! Polynomial claims live in the free algebra, not at a particular point.
//! Each distinct symbol is an indeterminate, indexed in a fixed order.
use super::terms::unsupported;
use crate::checkers::polynomial::reading::Atoms;
use cedar_kernel::{BuiltinFunction, Certificate, Ctx, Error, Expr, NodeView, Rational};
use cedar_lean::LeanClaim;

pub(super) fn tuple<'w>(ctx: &Ctx<'w>, e: Expr) -> Result<&'w [Expr], Error> {
    match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Tuple.id() => Ok(arguments),
        _ => Err(unsupported("expected a certificate tuple")),
    }
}
pub(super) fn binds(ctx: &Ctx<'_>, c: &Certificate, fields: &[Expr]) -> Result<(), Error> {
    if tuple(ctx, c.claim)? != fields {
        return Err(unsupported("claim does not match its witnesses"));
    }
    Ok(())
}
fn coefficient(q: &Rational) -> String {
    format!(
        "(MvPolynomial.C ({} / {} : ℚ))",
        q.numerator(),
        q.denominator()
    )
}
// Polynomial funext over the infinite field ℚ makes rational coefficients
// available to `ring` even though MvPolynomial itself is not a field.
const RING: &str = "apply MvPolynomial.funext; intro v; simp only [map_add, map_mul, map_sub, map_pow, map_zero, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X] <;> ring1";
fn term(n: usize, ts: impl IntoIterator<Item = (Vec<u32>, Rational)>) -> String {
    let mut parts = vec![];
    for (powers, q) in ts {
        let mut part = coefficient(&q);
        for (i, power) in powers.iter().enumerate() {
            if *power > 0 {
                part.push_str(&format!(" * MvPolynomial.X ({i} : Fin {n}) ^ {power}"));
            }
        }
        parts.push(part);
    }
    let sum = if parts.is_empty() {
        "0".into()
    } else {
        parts.join(" + ")
    };
    format!("({sum} : MvPolynomial (Fin {n}) ℚ)")
}
pub(super) fn gcd(ctx: &Ctx<'_>, c: &Certificate) -> Result<LeanClaim, Error> {
    let p = &c.payload;
    if !matches!(p.len(), 5 | 7) {
        return Err(unsupported("gcd cofactor count"));
    }
    binds(ctx, c, &p[..3])?;
    let atoms = Atoms::of(ctx, p)?;
    for &e in &atoms.list {
        if !matches!(ctx.view(e)?, NodeView::Symbol(_)) {
            return Err(unsupported("non-symbol gcd indeterminate"));
        }
    }
    let n = atoms.list.len();
    let mut terms = vec![];
    let mut inverse = None;
    for (i, &e) in p.iter().enumerate() {
        let poly = atoms
            .polynomial(ctx, e)?
            .ok_or_else(|| unsupported("non-polynomial gcd"))?;
        if (3..5).contains(&i)
            && let Some(q) = poly.constant_value()
            && !q.is_zero()
        {
            inverse = Some((i, coefficient(&q.reciprocal(ctx.run())?.real)));
        }
        let mut list = vec![];
        for (m, q) in poly.terms() {
            if !q.imaginary.is_zero() {
                return Err(unsupported("non-rational coefficient"));
            }
            list.push((m.clone(), q.real.clone()));
        }
        list.sort_by(|a, b| a.0.cmp(&b.0));
        terms.push(term(n, list));
    }
    if p.len() == 5 {
        let Some((i, inv)) = inverse else {
            return Err(unsupported("no Bézout witness or unit cofactor"));
        };
        for j in 3..5 {
            terms.push(if i == j { inv.clone() } else { "0".into() });
        }
    }
    let [a, b, g, u, v, s, t] = terms.as_slice() else {
        unreachable!()
    };
    Ok(LeanClaim {
        imports: vec![
            "Mathlib.Data.Rat.Denumerable".into(),
            "Mathlib.Algebra.MvPolynomial.Funext".into(),
            "Mathlib.Tactic.Ring".into(),
        ],
        statement: format!(":\n    {g} ∣ {a} ∧ {g} ∣ {b} ∧ {g} = {s} * {a} + {t} * {b}"),
        proof: format!("  refine ⟨⟨{u}, ?_⟩, ⟨{v}, ?_⟩, ?_⟩\n  all_goals {RING}\n"),
    })
}
