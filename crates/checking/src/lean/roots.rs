//! Closed algebraic values. Render exact rationals, positive real square
//! roots and the imaginary unit; never substitute decimal approximations.
mod isolation;
mod minimal;
use super::polynomial::{binds, tuple};
use super::terms::unsupported;
use crate::checkers::roots::reading::{number, read_lambda};
use verin_kernel::{BuiltinFunction, Certificate, Ctx, Error, Expr, NodeView, Rational};
use verin_lean::LeanClaim;
use verin_polynomials::RationalPolynomial as P;

fn q(x: &Rational) -> String {
    if x.is_integer() {
        format!("({})", x.numerator())
    } else {
        format!("({} / {})", x.numerator(), x.denominator())
    }
}
fn poly(p: &P, ty: &str) -> String {
    let mut parts = vec![];
    for (i, c) in p.coefficients().iter().enumerate().rev() {
        if c.is_zero() && !(ty == "ℚ" && p.degree() == Some(2)) {
            continue;
        }
        let mut t = format!("Polynomial.C ({} : {ty})", q(c));
        if i > 0 {
            t.push_str(" * Polynomial.X");
            if i > 1 {
                t.push_str(&format!("^{i}"));
            }
        }
        parts.push(t);
    }
    if parts.is_empty() {
        format!("(0 : Polynomial {ty})")
    } else {
        format!("({})", parts.join(" + "))
    }
}
fn polynomial(ctx: &Ctx<'_>, e: Expr) -> Result<P, Error> {
    let p = read_lambda(ctx, e)?.ok_or_else(|| unsupported("expected a polynomial lambda"))?;
    Ok(P::from_integer_polynomial(&p))
}
fn integer(ctx: &Ctx<'_>, e: Expr) -> Result<i64, Error> {
    if let NodeView::Integer(i) = ctx.view(e)?
        && let Some(n) = i.to_i64()
    {
        return Ok(n);
    }
    Err(unsupported("invalid root index"))
}
#[derive(Default)]
struct Values {
    radicands: Vec<String>,
}
impl Values {
    fn value(&mut self, ctx: &Ctx<'_>, e: Expr, real: bool) -> Result<String, Error> {
        if let Some(v) = number(ctx, e)? {
            return Ok(q(&v));
        }
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(e)?
        else {
            return Err(unsupported("non-arithmetic algebraic value"));
        };
        if function == BuiltinFunction::Multiply.id() || function == BuiltinFunction::Add.id() {
            let op = if function == BuiltinFunction::Multiply.id() {
                " * "
            } else {
                " + "
            };
            let parts = arguments
                .iter()
                .map(|&x| self.value(ctx, x, real))
                .collect::<Result<Vec<_>, _>>()?;
            return Ok(format!("({})", parts.join(op)));
        }
        if function == BuiltinFunction::Power.id()
            && let &[a, b] = arguments
            && let Some(ex) = number(ctx, b)?
        {
            if ex.is_integer()
                && let Some(k) = ex.numerator().to_i64()
                && k >= 0
            {
                return Ok(format!("({}^{k})", self.value(ctx, a, real)?));
            }
            if ex.numerator().to_i64() == Some(1)
                && ex.denominator().to_i64() == Some(2)
                && let Some(a) = number(ctx, a)?
            {
                if !real && a == Rational::ONE.negate() {
                    return Ok("Complex.I".into());
                }
                if a.signum() > 0 {
                    let a = q(&a);
                    if !self.radicands.contains(&a) {
                        self.radicands.push(a.clone());
                    }
                    return Ok(if real {
                        format!("(Real.sqrt {a})")
                    } else {
                        format!("((Real.sqrt {a}) : ℂ)")
                    });
                }
            }
        }
        Err(unsupported(
            "algebraic value outside the square-root fragment",
        ))
    }
    fn arithmetic(&self) -> String {
        let mut tactic="norm_num [Complex.ext_iff, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt, abs_of_pos, abs_of_neg] <;> try ring_nf".to_string();
        if !self.radicands.is_empty() {
            let facts = self
                .radicands
                .iter()
                .flat_map(|x| {
                    [
                        format!("Real.sq_sqrt (by norm_num : (0:ℝ) ≤ {x})"),
                        format!("Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < {x})"),
                    ]
                })
                .collect::<Vec<_>>();
            tactic.push_str(&format!("\nall_goals nlinarith [{}]", facts.join(", ")));
        }
        tactic
    }
}
const EVAL: &str = "norm_num [Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt] <;> ring_nf <;> norm_num [Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt] <;> ring1";
const ID: &str = "apply Polynomial.funext; intro t; norm_num <;> ring1";
fn script(facts: Vec<(String, String)>) -> LeanClaim {
    let (mut props, proofs): (Vec<_>, Vec<_>) = facts.into_iter().unzip();
    let mut proof = String::new();
    for (i, t) in proofs.iter().enumerate() {
        proof.push_str(&format!(
            "  have fact{i} : {} := by\n    {}\n",
            props[i],
            t.replace('\n', "\n    ")
        ));
    }
    let names = (0..props.len())
        .map(|i| format!("fact{i}"))
        .collect::<Vec<_>>();
    for p in &mut props {
        *p = format!("({p})");
    }
    proof.push_str(&format!(
        "  exact {}\n",
        super::statement::anonymous(&names)
    ));
    LeanClaim {
        imports: vec!["Verin.Replay.Minimal".into()],
        statement: format!(":\n    {}", props.join(" ∧\n    ")),
        proof,
    }
}
/// The theorem has no variable and no premise: it concludes that the roots
/// exist.
pub(super) fn claim(ctx: &Ctx<'_>, c: &Certificate, isolation: bool) -> Result<LeanClaim, Error> {
    binds(ctx, c, &c.payload)?;
    // Never promote a malformed witness (including the modular lift data
    // when the Lean proof instead uses a discriminant).
    // Witness validation and proof level are distinct: the kernel can
    // check a winding or irreducibility proof outside the extracted path.
    let ready = if isolation {
        crate::checkers::roots::isolation_replay_ready(ctx, &c.payload)?
    } else {
        crate::checkers::roots::minimal::validated(ctx, &c.payload)?.is_some()
    };
    if !ready {
        return Err(unsupported("unverified root or factor witnesses"));
    }
    if isolation {
        isolation::claim(ctx, &c.payload)
    } else {
        minimal::claim(ctx, &c.payload)
    }
}
