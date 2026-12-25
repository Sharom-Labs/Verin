//! Gruntz's algorithm for limits of exp-log functions at `+∞` (D. Gruntz,
//! *On computing limits in a symbolic manipulation system*, ETH Zürich
//! 1996), on Verin's series engine.
//!
//! For `f(y)`, `y → +∞`, `y` a positive real symbol:
//!
//! 1. [`mrv`]: the set Ω of most rapidly varying subexpressions, compared
//!    by `lim log(f)/log(g)` (recursively). If `y` itself is in Ω, every
//!    `y` is replaced by `exp(y)` ("moving up") and Ω computed again.
//! 2. [`rewrite`]: one element `exp(G)` of Ω with `G → -∞` becomes the new
//!    variable `ω = exp(G) → 0⁺`, and every element `exp(h)` of Ω is
//!    rewritten as `exp(h - c·G)·ω^c`, `c = lim h/G`; what remains of `y`
//!    varies more slowly than any power of `ω`.
//! 3. The leading term `c₀·ω^e` of the result in `ω` (the series engine,
//!    one-sided at `0`), with `log ω` replaced by `G`: `e > 0` gives `0`,
//!    `e < 0` gives `±∞` by the [`sign`] of `c₀`, and `e = 0` gives the
//!    limit of `c₀`, a strictly simpler problem.
//!
//! Every recursion is bounded ([`DEPTH`], [`BUDGET`]); running out is
//! "undecided", never an answer.

mod equivalent;
mod generalized;
mod growth;
mod mrv;
mod rewrite;
mod sign;

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, IdMap, Integer, NodeView, SymbolOptions};

use super::outcome::{Outcome, Stop, constant_sign};
use crate::derivative::dependence::Dependence;
use crate::series::leading::Leading;

/// Nested limit computations deeper than this are undecided.
const DEPTH: u32 = 40;
/// Limit computations per call beyond this are undecided.
const BUDGET: u32 = 4000;
/// Times one problem may move up (`y → exp(y)`).
const MOVES_UP: u32 = 8;

/// The leading behavior of `f` as `ω → 0⁺`.
pub(crate) enum Lead {
    /// `f = O(ω^r)` for some `r > 0`, nothing more known.
    Vanishes,
    /// `c·ω^e` with `c` free of `ω`; only the sign of `e` matters.
    Term {
        coefficient: Expr,
        numerator: i64,
        /// Whether `c` may be far smaller than its class allows, so that
        /// `c·ω^e` need not be the leading term ([`mrv::Mrv::may_vanish`]).
        may_vanish: bool,
    },
}

pub(crate) struct Gruntz<'c, 'w> {
    pub(crate) ctx: &'c Ctx<'w>,
    /// The variable, a positive real tending to `+∞`.
    pub(crate) y: Expr,
    /// The series variable `ω` (one for every rewrite: it never outlives
    /// the expansion it is made for).
    omega: Expr,
    dependence: Dependence,
    limits: IdMap<Expr, Outcome>,
    /// Comparisons of exponential scales against `y`, by exponential node.
    against_variable: IdMap<Expr, Option<mrv::Comparison>>,
    depth: u32,
    spent: u32,
    /// Rule theorems the steps rely on.
    pub(crate) cites: Vec<&'static str>,
}

/// A positive real fresh symbol, unique within this call.
pub(crate) fn positive_symbol(ctx: &Ctx<'_>, index: u32) -> Result<Expr, Error> {
    let set = ctx.registry().function("PositiveReals").ok_or_else(|| {
        Error::new(
            verin_kernel::ErrorKind::Internal,
            "internal error: the set 'PositiveReals' is not registered; please report this bug",
        )
    })?;
    let domain = ctx.construct(set, &[])?;
    ctx.fresh_symbol(
        index,
        SymbolOptions {
            domain: Some(domain),
            ..SymbolOptions::default()
        },
    )
}

impl<'c, 'w> Gruntz<'c, 'w> {
    pub(crate) fn new(ctx: &'c Ctx<'w>, y: Expr, omega: Expr) -> Result<Self, Error> {
        Ok(Gruntz {
            ctx,
            y,
            omega,
            dependence: Dependence::new(ctx, vec![y])?,
            limits: IdMap::default(),
            against_variable: IdMap::default(),
            depth: 0,
            spent: 0,
            cites: Vec::new(),
        })
    }

    pub(crate) fn mentions(&mut self, e: Expr) -> Result<bool, Error> {
        self.dependence.mentions(self.ctx, e, 0)
    }

    pub(crate) fn cite(&mut self, name: &'static str) {
        if !self.cites.contains(&name) {
            self.cites.push(name);
        }
    }

    /// The limit of `e` as `y → +∞`.
    pub(crate) fn limit(&mut self, e: Expr) -> Result<Outcome, Stop> {
        if !self.mentions(e)? {
            return Ok(Outcome::Value(e));
        }
        if let Some(known) = self.limits.get(&e) {
            return Ok(known.clone());
        }
        if let NodeView::Guarded { value, conditions } = self.ctx.view(e)? {
            // An exp-log function that is not identically zero has no zeros
            // near `+∞` (Hardy's field), so `u ≠ 0` holds eventually; other
            // guards are not read.
            for &condition in conditions {
                if !super::operation::is_nonzero_guard(self.ctx, condition)? {
                    return Err(Stop::Undecided);
                }
            }
            self.cite("Verin.Rules.limitEventuallyNonzero");
            return self.limit(value);
        }
        self.ctx.check().map_err(Error::from)?;
        self.spent += 1;
        if self.depth >= DEPTH || self.spent >= BUDGET {
            return Err(Stop::Undecided);
        }
        self.depth += 1;
        let result = self.limit_uncached(e);
        self.depth -= 1;
        let result = result?;
        self.limits.insert(e, result.clone());
        Ok(result)
    }

    fn limit_uncached(&mut self, e: Expr) -> Result<Outcome, Stop> {
        if e == self.y {
            return Ok(Outcome::PositiveInfinity);
        }
        if let Some(result) = super::special_functions::error_function_tail(self, e)? {
            return Ok(result);
        }
        if let Some(result) = super::special_functions::integral_tail(self, e)? {
            return Ok(result);
        }
        // Resolve real outer heads before putting their entire nest into
        // MRV classes. In particular exp(exp(...)) only needs the limit
        // of each successive argument once, with no change of scale.
        if let NodeView::Call {
            function,
            arguments: [argument],
        } = self.ctx.view(e)?
            && (function == BuiltinFunction::Exp.id() || function == BuiltinFunction::Log.id())
            && super::outcome::is_real(self.ctx, *argument)?
        {
            let is_exp = function == BuiltinFunction::Exp.id();
            match super::outcome::soften(self.limit(*argument))? {
                Some(Outcome::PositiveInfinity) => {
                    self.cite(if is_exp {
                        "Verin.Rules.expInfinity"
                    } else {
                        "Verin.Rules.logInfinity"
                    });
                    return Ok(Outcome::PositiveInfinity);
                }
                Some(Outcome::NegativeInfinity) if is_exp => {
                    self.cite("Verin.Rules.expNegativeInfinity");
                    return Ok(Outcome::Value(self.ctx.integer(Integer::ZERO)?));
                }
                _ => {}
            }
        }
        match self.lead(e)? {
            Lead::Vanishes => Ok(Outcome::Value(self.ctx.integer(Integer::ZERO)?)),
            Lead::Term {
                coefficient,
                numerator,
                may_vanish,
            } => {
                if numerator > 0 {
                    return Ok(Outcome::Value(self.ctx.integer(Integer::ZERO)?));
                }
                if numerator < 0 {
                    if may_vanish && self.mrv(coefficient)?.may_vanish {
                        return Err(Stop::Undecided);
                    }
                    let sign = self.sign(coefficient)?;
                    if sign == 0 {
                        return Err(Stop::Undecided);
                    }
                    return Ok(Outcome::infinite(sign));
                }
                self.limit(coefficient)
            }
        }
    }

    /// The leading term of `e` in the most rapidly varying scale.
    pub(crate) fn lead(&mut self, e: Expr) -> Result<Lead, Stop> {
        let mut e = e;
        for _ in 0..MOVES_UP {
            let omega_set = self.mrv(e)?;
            if omega_set.is_empty() {
                // Nothing varies: `e` does not mention `y` after all.
                return Ok(Lead::Term {
                    coefficient: e,
                    numerator: 0,
                    may_vanish: false,
                });
            }
            if omega_set.has_variable {
                e = self.move_up(e)?;
                continue;
            }
            return self.lead_in_omega(e, &omega_set);
        }
        Err(Stop::Undecided)
    }

    /// `e` with `y` replaced by `exp(y)`.
    fn move_up(&mut self, e: Expr) -> Result<Expr, Stop> {
        let exp_y = self
            .ctx
            .construct_builtin(verin_kernel::BuiltinFunction::Exp, &[self.y])?;
        Ok(verin_rewriting::substitute_exact(
            self.ctx,
            e,
            &[(self.y, exp_y)],
        )?)
    }

    fn lead_in_omega(&mut self, e: Expr, set: &mrv::Mrv) -> Result<Lead, Stop> {
        let may_vanish = set.may_vanish;
        let (f, log_omega) = self.rewrite(e, &set.elements)?;
        let place = crate::series::point::Place {
            variable: self.omega,
            point: crate::series::point::Point::Finite(self.ctx.integer(Integer::ZERO)?),
            side: crate::series::point::Side::Right,
        };
        let found =
            crate::series::leading::leading_term_beyond(self.ctx, f, place, true, Some(log_omega));
        let Some(found) = super::outcome::attempt(found)? else {
            // Exponents the series engine can't hold (not rational).
            return match self.generalized(f, log_omega)? {
                Some(term) => {
                    let sign = match constant_sign(self.ctx, term.exponent) {
                        Ok(sign) => sign,
                        Err(Stop::Error(error)) => return Err(Stop::Error(error)),
                        Err(_) => return Err(Stop::Undecided),
                    };
                    self.cite("Verin.Rules.limitGeneralizedLeadingTerm");
                    Ok(Lead::Term {
                        coefficient: term.coefficient,
                        numerator: i64::from(sign),
                        may_vanish,
                    })
                }
                None => Err(Stop::Undecided),
            };
        };
        // `u ≠ 0` holds near `+∞` for an exp-log `u` not identically zero.
        // `¬(w ∈ NonpositiveReals)` holds for a `w` eventually positive.
        for &guard in &found.guards {
            if super::operation::is_nonzero_guard(self.ctx, guard)? {
                continue;
            }
            match crate::series::branches::off_cut_value(self.ctx, guard)? {
                Some(w) if self.sign(w)? == 1 => {}
                _ => return Err(Stop::Undecided),
            }
        }
        for cite in found.cites {
            self.cite(cite);
        }
        let term = match found.leading {
            Leading::Vanishes => return Ok(Lead::Vanishes),
            Leading::Term(term) if term.varies => return Err(Stop::Undecided),
            Leading::Term(term) => term,
        };
        // c = Σ c_k·(log ω)^k with log ω = G.
        let mut parts = Vec::with_capacity(term.by_log_power.len());
        for &(k, c) in &term.by_log_power {
            let power = self.ctx.power(
                log_omega,
                self.ctx.integer(Integer::from_u64(u64::from(k)))?,
            )?;
            parts.push(self.ctx.multiply(c, power)?);
        }
        let coefficient = match parts.as_slice() {
            [single] => *single,
            _ => self
                .ctx
                .construct_builtin(verin_kernel::BuiltinFunction::Add, &parts)?,
        };
        if is_zero(self.ctx, coefficient)? {
            // log ω cancelled: the term is not the leading one.
            return Err(Stop::Undecided);
        }
        Ok(Lead::Term {
            coefficient,
            numerator: term.numerator,
            may_vanish,
        })
    }
}

fn is_zero(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(matches!(ctx.view(e)?, NodeView::Integer(n) if n.signum() == 0))
}
