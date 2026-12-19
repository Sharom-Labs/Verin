//! Locally constant factors of non-integer powers, as in Rubi's piecewise
//! constant extraction (`∫ u (a v)^m = (a v)^m / v^m ∫ u v^m`).
//!
//! Over ℝ, a power `B^p` whose base is a product `c · Π Qᵢ^kᵢ` (a product, a
//! power `Q^k`, or a sum whose factorization over the rationals repeats a
//! factor), with `c`, `kᵢ`, and `p` free of the variable and each `Qᵢ`
//! real-valued, equals `R · Π Qᵢ^(kᵢ p)` with `R = B^p / Π Qᵢ^(kᵢ p)`. With
//! principal powers, `log B − Σ kᵢ log Qᵢ = log c + 2πi n` for an integer
//! `n` that can change only where some `Qᵢ` changes sign, so
//! `R = c^p e^(2πi n p)` is constant on every interval where each `Qᵢ ≠ 0`.
//! So `∫ f = R · ∫ f'` there, with `f'` the integrand with the powers split;
//! the answer carries the guards `Qᵢ ≠ 0` and is checked by differentiation
//! like every other.
//!
//! Only integer exponents distribute over products in the kernel; this
//! step lets rules written for `v^m` see integrands such as
//! `(c (a + b x)³)^(1/2)`, `(b x^n)^(1/2)`, and `(a² + 2abx + b²x²)^(5/2)`.

use verin_kernel::{BuiltinFunction, Error, ErrorKind, Expr, Integer, NodeView, Value};
use verin_osr::Domain;

use super::{Agenda, Rubi};
use crate::reading::integer_exponent;

/// `[(Qᵢ, kᵢ)]`: the factors of a base that mention the variable, with
/// their exponents.
pub(super) type Pieces = Vec<(Expr, Expr)>;

/// Nested splits of one factor, e.g. `((c u^2)^(1/3))^(1/2)`.
const DEEPEST: u32 = 4;

/// `f` with its powers split, the locally constant ratio, and the factors
/// that must not vanish.
struct Split {
    integrand: Expr,
    ratio: Expr,
    poles: Vec<Expr>,
}

impl Rubi<'_, '_, '_> {
    /// `∫ f` through its split powers when some factor of `f` is a
    /// non-integer power that splits; `None` when no factor does, or when
    /// the split integrand has no complete answer.
    pub(super) async fn by_power_factors(
        &self,
        agenda: &Agenda,
        f: Expr,
        depth: u32,
    ) -> Result<Option<Expr>, Error> {
        if self.domain != Domain::Real {
            return Ok(None);
        }
        let Some(split) = self.split(f)? else {
            return Ok(None);
        };
        let ctx = self.ctx();
        let mark = self.citations.borrow().len();
        let value = match self.anything(agenda, split.integrand, depth + 1).await? {
            Some(value) if verin_rewriting::is_complete(ctx, value)? => value,
            _ => {
                self.citations.borrow_mut().truncate(mark);
                return Ok(None);
            }
        };
        let zero = ctx.integer(Integer::ZERO)?;
        let guards = split
            .poles
            .into_iter()
            .map(|pole| ctx.construct_builtin(BuiltinFunction::NotEqual, &[pole, zero]))
            .collect::<Result<Vec<_>, _>>()?;
        let answer = match ctx.multiply(split.ratio, value) {
            Ok(answer) => answer,
            Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => {
                self.citations.borrow_mut().truncate(mark);
                return Ok(None);
            }
            Err(error) => return Err(error),
        };
        ctx.guarded(answer, &guards).map(Some)
    }

    fn split(&self, f: Expr) -> Result<Option<Split>, Error> {
        let ctx = self.ctx();
        let factors = match ctx.view(f)? {
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Multiply.id() => arguments.to_vec(),
            _ => vec![f],
        };
        let mut integrand = Vec::with_capacity(factors.len());
        let mut ratio = Vec::new();
        let mut poles = Vec::new();
        for factor in factors {
            let mut parts = Vec::new();
            if self.split_power(factor, &mut parts, &mut poles, 0)? {
                let product = ctx.construct_builtin(BuiltinFunction::Multiply, &parts)?;
                let minus_one = ctx.integer(Integer::from_i64(-1))?;
                ratio.push(factor);
                ratio.push(ctx.power(product, minus_one)?);
                integrand.extend(parts);
            } else {
                integrand.push(factor);
            }
        }
        if ratio.is_empty() {
            return Ok(None);
        }
        let integrand = ctx.construct_builtin(BuiltinFunction::Multiply, &integrand)?;
        if integrand == f {
            return Ok(None);
        }
        Ok(Some(Split {
            integrand,
            ratio: ctx.construct_builtin(BuiltinFunction::Multiply, &ratio)?,
            poles,
        }))
    }

    /// Whether `e` is `B^p` with `p` free of the variable and not an
    /// integer and `B` one of the bases above, its `Qᵢ` real-valued; then
    /// `parts` gets the split factors `Qᵢ^(kᵢ p)` and `poles` the `Qᵢ`.
    fn split_power(
        &self,
        e: Expr,
        parts: &mut Vec<Expr>,
        poles: &mut Vec<Expr>,
        nested: u32,
    ) -> Result<bool, Error> {
        let ctx = self.ctx();
        let NodeView::Call {
            function,
            arguments: &[base, p],
        } = ctx.view(e)?
        else {
            return Ok(false);
        };
        if function != BuiltinFunction::Power.id()
            || nested >= DEEPEST
            || integer_exponent(ctx, p)?.is_some()
            || self.mentions_variable(p)?
            || !self.mentions_variable(base)?
        {
            return Ok(false);
        }
        let pieces = match self.product_pieces(base)? {
            Some(pieces) => pieces,
            None => match self.repeated_factors(base)? {
                Some(pieces) => pieces,
                None => return Ok(false),
            },
        };
        let mut split = Vec::with_capacity(pieces.len());
        for (q, k) in pieces {
            if !self.integrator.is_real(q)? {
                return Ok(false);
            }
            let power = match ctx
                .multiply(k, p)
                .and_then(|exponent| ctx.power(q, exponent))
            {
                Ok(power) => power,
                Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => {
                    return Ok(false);
                }
                Err(error) => return Err(error),
            };
            split.push((q, power));
        }
        for (q, power) in split {
            if !poles.contains(&q) {
                poles.push(q);
            }
            if !self.split_power(power, parts, poles, nested + 1)? {
                parts.push(power);
            }
        }
        Ok(true)
    }

    /// `[(Qᵢ, kᵢ)]` for a product `c · Π Qᵢ^kᵢ` or a power `Q^k` (each `kᵢ`
    /// free of the variable), without the factors free of it.
    fn product_pieces(&self, base: Expr) -> Result<Option<Pieces>, Error> {
        let ctx = self.ctx();
        let one = ctx.integer(Integer::ONE)?;
        let piece = |a: Expr| -> Result<(Expr, Expr), Error> {
            Ok(match ctx.view(a)? {
                NodeView::Call {
                    function,
                    arguments: &[q, k],
                } if function == BuiltinFunction::Power.id() && !self.mentions_variable(k)? => {
                    (q, k)
                }
                _ => (a, one),
            })
        };
        match ctx.view(base)? {
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Multiply.id() => {
                let mut pieces = Vec::with_capacity(arguments.len());
                for &a in arguments {
                    if self.mentions_variable(a)? {
                        pieces.push(piece(a)?);
                    }
                }
                Ok(Some(pieces))
            }
            NodeView::Call { function, .. } if function == BuiltinFunction::Power.id() => {
                let (q, k) = piece(base)?;
                Ok((k != one).then(|| vec![(q, k)]))
            }
            _ => Ok(None),
        }
    }

    /// The pieces of a sum's factorization over the rationals when some
    /// factor that mentions the variable is repeated, as in Rubi's rules
    /// for `(a + b x + c x²)^p` with `b² − 4ac = 0`.
    fn repeated_factors(&self, base: Expr) -> Result<Option<Pieces>, Error> {
        let ctx = self.ctx();
        if !matches!(ctx.view(base)?, NodeView::Call { function, .. } if function == BuiltinFunction::Add.id())
        {
            return Ok(None);
        }
        if let Some(known) = self.factored.borrow().get(&base) {
            return Ok(known.clone());
        }
        let found = self.factor_repeated(base)?;
        self.factored.borrow_mut().insert(base, found.clone());
        Ok(found)
    }

    fn factor_repeated(&self, base: Expr) -> Result<Option<Pieces>, Error> {
        let ctx = self.ctx();
        if ctx.operation("factor").is_none() {
            return Ok(None);
        }
        let factored = match ctx.call_named("factor", &[Value::Expr(base)]) {
            Ok(Value::Expr(factored)) => factored,
            Ok(_) => return Ok(None),
            Err(error) if error.kind.interruption().is_some() => return Err(error),
            Err(_) => return Ok(None),
        };
        if !verin_rewriting::is_complete(ctx, factored)? {
            return Ok(None);
        }
        let Some(pieces) = self.product_pieces(factored)? else {
            return Ok(None);
        };
        let repeated = pieces.iter().try_fold(false, |found, &(_, k)| {
            Ok::<_, Error>(found || integer_exponent(ctx, k)?.is_some_and(|k| k >= 2))
        })?;
        Ok(repeated.then_some(pieces))
    }
}
