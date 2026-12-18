//! Normalize an affine phase and use linearity in its Laurent basis.
//! Only integer powers distribute. S and C are a single circular or
//! hyperbolic pair; neither tan nor its reciprocal introduces a new atom.
use super::{Agenda, Rubi};
use crate::{dependence::Dependence, reading::integer_exponent};
use std::collections::BTreeMap;
use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, Integer, NodeView};

type Terms = BTreeMap<(i32, i32), Expr>;

struct Expansion<'c, 'w> {
    ctx: &'c Ctx<'w>,
    dep: Dependence,
    phase: Option<(Expr, bool)>,
    fuel: usize,
    poles: Vec<Expr>,
}

impl Expansion<'_, '_> {
    fn product(&mut self, a: &Terms, b: &Terms) -> Result<Option<Terms>, Error> {
        let mut out = Terms::new();
        let zero = self.ctx.integer(Integer::ZERO)?;
        for (&(i, j), &x) in a {
            for (&(m, n), &y) in b {
                if self.fuel == 0 || (i + m).abs() + (j + n).abs() > 24 {
                    return Ok(None);
                }
                self.fuel -= 1;
                let c = out.entry((i + m, j + n)).or_insert(zero);
                *c = self.ctx.add(*c, self.ctx.multiply(x, y)?)?;
            }
        }
        Ok(Some(out))
    }

    fn read(&mut self, e: Expr, depth: u32) -> Result<Option<Terms>, Error> {
        if depth > 16 || self.fuel == 0 {
            return Ok(None);
        }
        self.fuel -= 1;
        let ctx = self.ctx;
        if !self.dep.mentions(ctx, e)? {
            return Ok(ctx
                .facts(e)?
                .is_finite_scalar()
                .then(|| Terms::from([((0, 0), e)])));
        }
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(e)?
        else {
            return Ok(None);
        };
        let one = ctx.integer(Integer::ONE)?;
        if let &[u] = arguments {
            let is = |name| ctx.registry().function(name) == Some(function);
            let key = if is("sin") || is("sinh") {
                (1, 0)
            } else if is("cos") || is("cosh") {
                (0, 1)
            } else if is("tan") || is("tanh") {
                (1, -1)
            } else {
                return Ok(None);
            };
            if is("tan") {
                self.poles.push(ctx.construct_builtin(F::Cos, &[u])?);
            }
            let pair = (u, is("sinh") || is("cosh") || is("tanh"));
            if self.phase.replace(pair).is_some_and(|p| p != pair) {
                return Ok(None);
            }
            return Ok(Some(Terms::from([(key, one)])));
        }
        let mut out = Terms::from([((0, 0), one)]);
        if function == F::Power.id() {
            let Some(n) =
                integer_exponent(ctx, arguments[1])?.filter(|n| (1..=12).contains(&n.abs()))
            else {
                return Ok(None);
            };
            let Some(base) = self.read(arguments[0], depth + 1)? else {
                return Ok(None);
            };
            if n < 0 {
                // Only invert a lone wave. Do not divide out parameters.
                if base.len() != 1 {
                    return Ok(None);
                }
                let (&(i, j), &c) = base.first_key_value().unwrap();
                let n = n as i32;
                if c != one || (i.abs() + j.abs()) * (-n) > 24 {
                    return Ok(None);
                }
                self.poles.push(arguments[0]);
                return Ok(Some(Terms::from([((i * n, j * n), one)])));
            }
            for _ in 0..n {
                let Some(p) = self.product(&out, &base)? else {
                    return Ok(None);
                };
                out = p;
            }
        } else if function == F::Add.id() {
            out.clear();
            let zero = ctx.integer(Integer::ZERO)?;
            for &a in arguments {
                let Some(terms) = self.read(a, depth + 1)? else {
                    return Ok(None);
                };
                for (key, v) in terms {
                    let c = out.entry(key).or_insert(zero);
                    *c = ctx.add(*c, v)?;
                }
            }
        } else if function == F::Multiply.id() {
            for &a in arguments {
                let Some(terms) = self.read(a, depth + 1)? else {
                    return Ok(None);
                };
                let Some(p) = self.product(&out, &terms)? else {
                    return Ok(None);
                };
                out = p;
            }
        } else {
            return Ok(None);
        }
        Ok(Some(out))
    }
}

impl Rubi<'_, '_, '_> {
    pub(super) async fn waves(
        &self,
        agenda: &Agenda,
        f: Expr,
        depth: u32,
    ) -> Result<Option<Expr>, Error> {
        let ctx = self.ctx();
        let x = self.variable();
        let mut expansion = Expansion {
            ctx,
            dep: Dependence::new(x),
            phase: None,
            fuel: 128,
            poles: vec![],
        };
        let Some(terms) = expansion.read(f, 0)? else {
            return Ok(None);
        };
        let Some((u, hyper)) = expansion.phase else {
            return Ok(None);
        };
        if terms.len() > 12 || !self.integrator.is_real(u)? {
            return Ok(None);
        }
        let b = self.integrator.builder(vec![])?;
        let Some(phase) = super::coordinate::polynomial(&b, &mut expansion.dep, u, &mut 32)? else {
            return Ok(None);
        };
        let &[_, slope] = phase.as_slice() else {
            return Ok(None);
        };
        let Some(split) = self.split_slope(slope)? else {
            return Ok(None);
        };
        let s = b.function(if hyper { "sinh" } else { "sin" }, x)?;
        let c = b.function(if hyper { "cosh" } else { "cos" }, x)?;
        let power = |v, k| {
            if k == 0 {
                b.integer(1)
            } else {
                ctx.power(v, b.integer(i64::from(k))?)
            }
        };
        let mut parts = vec![];
        for ((i, j), coefficient) in terms {
            let term = ctx.multiply(power(s, i)?, power(c, j)?)?;
            if term == f {
                return Ok(None);
            }
            let Some(primitive) = self.residual(agenda, term, u, depth + 1).await? else {
                return Ok(None);
            };
            let at = verin_rewriting::substitute(ctx, primitive, &[(x, u)])?;
            parts.push(ctx.multiply(coefficient, at)?);
        }
        let generic = b.divide(b.add(&parts)?, slope)?;
        // Collect before cancellation: expanding tan(u) cos(u) into sin(u)
        // must not remove the original pole at cos(u) = 0.
        let mut guards = Vec::new();
        for pole in expansion.poles {
            let guard = ctx.construct_builtin(F::NotEqual, &[pole, b.integer(0)?])?;
            match verin_rewriting::decide_condition(ctx, guard)? {
                verin_kernel::Truth::True => {}
                verin_kernel::Truth::False => return Ok(None),
                verin_kernel::Truth::Unknown | verin_kernel::Truth::UnknownWith(_) => {
                    guards.push(guard)
                }
            }
        }
        let generic = ctx.guarded(generic, &guards)?;
        if split {
            self.split_nonzero(agenda, f, generic, &[slope], depth)
                .await
                .map(Some)
        } else {
            Ok(Some(generic))
        }
    }
}
