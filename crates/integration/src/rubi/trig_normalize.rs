//! Alternate spelling for circular integrands after ordinary profile search.
//! Only use pointwise identities: tangent as a ratio, and the Pythagorean
//! complement. In particular, keep outer (possibly fractional) powers intact.
use super::{Agenda, Rubi};
use crate::reading::integer_exponent;
use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, Expr, FunctionId, Integer, NodeView, StandardDomain,
};

pub(super) fn has_circular_call(calls: &[FunctionId]) -> bool {
    calls
        .iter()
        .any(|&f| f == F::Sin.id() || f == F::Cos.id() || f == F::Tan.id())
}

struct Normalizer<'c, 'w> {
    ctx: &'c Ctx<'w>,
    remaining: u32,
    poles: Vec<Expr>,
    zero: Expr,
    one: Expr,
    minus_one: Expr,
    square: Expr,
    inverse_square: Expr,
}

impl Normalizer<'_, '_> {
    fn pole(&mut self, e: Expr) {
        if !self.poles.contains(&e) {
            self.poles.push(e);
        }
    }

    /// A binary sum can use a complementary square or `1 + tan² = sec²`.
    /// The coefficient need not be numeric; do not divide out a factor.
    fn square_sum(&mut self, terms: &[Expr]) -> Result<Option<Expr>, Error> {
        let &[a, b] = terms else { return Ok(None) };
        let ctx = self.ctx;
        for (constant, scaled) in [(a, b), (b, a)] {
            let factors = match ctx.view(scaled)? {
                NodeView::Call {
                    function,
                    arguments,
                } if function == F::Multiply.id() => arguments,
                _ => std::slice::from_ref(&scaled),
            };
            if factors.len() > 8 {
                continue;
            }
            for (i, &factor) in factors.iter().enumerate() {
                let NodeView::Call {
                    function,
                    arguments: &[base, n],
                } = ctx.view(factor)?
                else {
                    continue;
                };
                if function != F::Power.id() || n != self.square {
                    continue;
                }
                let NodeView::Call {
                    function,
                    arguments: &[u],
                } = ctx.view(base)?
                else {
                    continue;
                };
                let tangent = function == F::Tan.id();
                let other = if function == F::Cos.id() {
                    F::Sin
                } else if function == F::Sin.id() || tangent {
                    F::Cos
                } else {
                    continue;
                };
                let coefficient = match factors.len() {
                    1 => self.one,
                    _ => {
                        let parts: Vec<_> = factors
                            .iter()
                            .enumerate()
                            .filter_map(|(j, &part)| (i != j).then_some(part))
                            .collect();
                        ctx.construct_builtin(F::Multiply, &parts)?
                    }
                };
                if coefficient
                    == if tangent {
                        constant
                    } else {
                        ctx.multiply(self.minus_one, constant)?
                    }
                {
                    let base = ctx.construct_builtin(other, &[u])?;
                    let exponent = if tangent {
                        self.pole(base);
                        self.inverse_square
                    } else {
                        self.square
                    };
                    return ctx.multiply(constant, ctx.power(base, exponent)?).map(Some);
                }
            }
        }
        // Factor the common positive wave power without division. This is
        // the same complement, e.g. w³ − w⁵ becomes w³·(complement)².
        if let (Some((left, l, lc)), Some((right, r, rc))) =
            (self.wave_term(a)?, self.wave_term(b)?)
            && left == right
            && (l - r).abs() == 2
            && lc == ctx.multiply(self.minus_one, rc)?
        {
            let (power, coefficient) = if l < r { (l, lc) } else { (r, rc) };
            let NodeView::Call {
                function,
                arguments: &[u],
            } = ctx.view(left)?
            else {
                return Ok(None);
            };
            let other = if function == F::Cos.id() {
                F::Sin
            } else {
                F::Cos
            };
            let complement = ctx.construct_builtin(other, &[u])?;
            let common = ctx.power(left, ctx.integer(Integer::from_i64(power))?)?;
            return ctx
                .construct_builtin(
                    F::Multiply,
                    &[coefficient, common, ctx.power(complement, self.square)?],
                )
                .map(Some);
        }
        Ok(None)
    }

    // Read one positive power of one circular wave, times a coefficient.
    // Ambiguous products with several such factors are simply not factored.
    fn wave_term(&self, term: Expr) -> Result<Option<(Expr, i64, Expr)>, Error> {
        let ctx = self.ctx;
        let factors = match ctx.view(term)? {
            NodeView::Call {
                function,
                arguments,
            } if function == F::Multiply.id() => arguments,
            _ => std::slice::from_ref(&term),
        };
        if factors.len() > 8 {
            return Ok(None);
        }
        let mut wave = None;
        let mut coefficient = Vec::new();
        for &factor in factors {
            let (base, k) = match ctx.view(factor)? {
                NodeView::Call {
                    function,
                    arguments: &[base, exponent],
                } if function == F::Power.id() => (
                    base,
                    integer_exponent(ctx, exponent)?.filter(|n| (1..=24).contains(n)),
                ),
                _ => (factor, Some(1)),
            };
            if let Some(k) = k
                && matches!(ctx.view(base)?, NodeView::Call { function, arguments: [_] } if function == F::Sin.id() || function == F::Cos.id())
            {
                if wave.replace((base, k)).is_some() {
                    return Ok(None);
                }
            } else {
                coefficient.push(factor);
            }
        }
        let Some((wave, power)) = wave else {
            return Ok(None);
        };
        Ok(Some((
            wave,
            power,
            if coefficient.is_empty() {
                self.one
            } else {
                ctx.construct_builtin(F::Multiply, &coefficient)?
            },
        )))
    }

    fn read(&mut self, e: Expr, depth: u32) -> Result<Option<Expr>, Error> {
        if self.remaining == 0 || depth == 12 {
            return Ok(None);
        }
        self.remaining -= 1;
        let ctx = self.ctx;
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(e)?
        else {
            return Ok(Some(e));
        };
        if function == F::Tan.id() {
            let [u] = arguments else { return Ok(None) };
            if !ctx
                .facts(*u)?
                .domain
                .standard
                .contains(StandardDomain::REALS)
            {
                return Ok(None);
            }
            let s = ctx.construct_builtin(F::Sin, &[*u])?;
            let c = ctx.construct_builtin(F::Cos, &[*u])?;
            self.pole(c);
            return ctx.multiply(s, ctx.power(c, self.minus_one)?).map(Some);
        }
        if function == F::Power.id() {
            let [base, n] = arguments else {
                return Ok(None);
            };
            let NodeView::Integer(k) = ctx.view(*n)? else {
                // No change to powers with noninteger branch semantics.
                return Ok(Some(e));
            };
            let negative = k.is_negative();
            let Some(replaced) = self.read(*base, depth + 1)? else {
                return Ok(None);
            };
            if negative {
                // A rewrite of a sibling can also cancel this denominator.
                self.pole(*base);
            }
            return if replaced == *base {
                Ok(Some(e))
            } else {
                ctx.power(replaced, *n).map(Some)
            };
        }
        if function != F::Add.id() && function != F::Multiply.id() {
            return Ok(Some(e));
        }
        if function == F::Add.id()
            && let Some(complement) = self.square_sum(arguments)?
        {
            return Ok(Some(complement));
        }
        if arguments.len() > self.remaining as usize {
            return Ok(None);
        }
        // Probe the original children first. No alternative spelling means
        // no allocation or canonical reconstruction at this node.
        let mut parts = None;
        for (i, &part) in arguments.iter().enumerate() {
            let Some(value) = self.read(part, depth + 1)? else {
                return Ok(None);
            };
            if let Some(parts) = &mut parts {
                Vec::push(parts, value);
            } else if value != part {
                let mut changed = Vec::with_capacity(arguments.len());
                changed.extend_from_slice(&arguments[..i]);
                changed.push(value);
                parts = Some(changed);
            }
        }
        match parts {
            Some(parts) => ctx.construct(function, &parts).map(Some),
            None => Ok(Some(e)),
        }
    }
}

impl Rubi<'_, '_, '_> {
    pub(super) async fn trig_normalized(
        &self,
        agenda: &Agenda,
        f: Expr,
        depth: u32,
    ) -> Result<Option<Expr>, Error> {
        let ctx = self.ctx();
        let mut n = Normalizer {
            ctx,
            remaining: 48,
            poles: Vec::new(),
            zero: ctx.integer(Integer::ZERO)?,
            one: ctx.integer(Integer::ONE)?,
            minus_one: ctx.integer(Integer::from_i64(-1))?,
            square: ctx.integer(Integer::from_i64(2))?,
            inverse_square: ctx.integer(Integer::from_i64(-2))?,
        };
        let Some(rewritten) = n.read(f, 0)?.filter(|&r| r != f) else {
            return Ok(None);
        };
        // Charge the same global work allowance; bound this extra attempt
        // independently of the main profile and the coordinate searches.
        let limit = self.step_limit.get();
        self.step_limit
            .set(limit.min(self.steps.get().saturating_add(self.most_steps / 16)));
        let answer = agenda.solve(rewritten, depth + 1).await;
        self.step_limit.set(limit);
        let Some(value) = answer? else {
            return Ok(None);
        };
        let guards = n
            .poles
            .into_iter()
            .map(|pole| ctx.construct_builtin(F::NotEqual, &[pole, n.zero]))
            .collect::<Result<Vec<_>, _>>()?;
        ctx.guarded(value, &guards).map(Some)
    }
}
