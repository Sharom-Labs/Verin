//! Fixed-parameter Jacobi derivatives on the certified real branch.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, Integer};

use super::{Differentiator, named::Named, parameterized_integrals::member};

pub(super) fn conditions(ctx: &Ctx<'_>, args: &[Expr], out: &mut Vec<Expr>) -> Result<(), Error> {
    let &[x, m] = args else {
        unreachable!("Jacobi arity is checked at construction")
    };
    let zero = ctx.integer(Integer::ZERO)?;
    let one = ctx.integer(Integer::ONE)?;
    for p in [x, m] {
        out.push(member(ctx, p, "Reals")?);
    }
    out.push(ctx.construct_builtin(B::LessOrEqual, &[zero, m])?);
    out.push(ctx.construct_builtin(B::LessOrEqual, &[m, one])?);
    Ok(())
}

impl Differentiator<'_, '_> {
    pub(super) fn jacobi_elliptic(&mut self, f: Named, args: &[Expr]) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let &[x, m] = args else {
            unreachable!("Jacobi arity is checked at construction")
        };
        if self.mentions(m)? {
            return Err(Error::new(
                ErrorKind::InvalidArgument {
                    parameter: "parameter".into(),
                },
                "the Jacobi derivative requires a fixed parameter",
            ));
        }
        let mut guards = Vec::new();
        conditions(ctx, args, &mut guards)?;
        self.definedness.add_conditions(&guards);
        let dx = self.argument(x)?;
        let minus = ctx.integer(Integer::from_i64(-1))?;
        let sn = || Named::JacobiSn.call(ctx, args);
        let cn = || Named::JacobiCn.call(ctx, args);
        let dn = || Named::JacobiDn.call(ctx, args);
        let at_one = m == self.one;
        let slope = match f {
            Named::JacobiSn => {
                self.cite(if at_one {
                    "Verin.Rules.derivativeJacobiSnAtOne"
                } else {
                    "Verin.Rules.derivativeJacobiSn"
                });
                self.multiply(&[cn()?, dn()?])?
            }
            Named::JacobiCn => {
                self.cite(if at_one {
                    "Verin.Rules.derivativeJacobiSechAtOne"
                } else {
                    "Verin.Rules.derivativeJacobiCn"
                });
                self.multiply(&[minus, sn()?, dn()?])?
            }
            Named::JacobiDn => {
                self.cite(if at_one {
                    "Verin.Rules.derivativeJacobiSechAtOne"
                } else {
                    "Verin.Rules.derivativeJacobiDn"
                });
                self.multiply(&[minus, m, sn()?, cn()?])?
            }
            Named::JacobiAmplitude => {
                self.cite(if at_one {
                    "Verin.Rules.derivativeJacobiAmplitudeAtOne"
                } else {
                    "Verin.Rules.derivativeJacobiAmplitude"
                });
                dn()?
            }
            _ => unreachable!("not a Jacobi elliptic function"),
        };
        ctx.multiply(slope, dx)
    }
}
