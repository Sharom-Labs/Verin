//! OSR terms to Cedar expressions, through construction: a rule's pattern
//! instance (to confirm a match), its replacement, and its conditions.
//!
//! The mapping is exact on the region an OSR rule speaks about: there each
//! OpenMath function's registry interpretation and Cedar's function agree
//! (`ln` is `log` on the positive reals over ℝ and off zero over ℂ, `root`
//! with 2 is `t^(1/2)` where `t ≥ 0` over ℝ and off the negative reals over
//! ℂ, integer powers are powers); see docs/design/osr.md.

use cedar_kernel::{BuiltinFunction, Ctx, Error, Expr, Integer};
use cedar_osr::Term;

use super::pattern::function_name;

/// What a residual integral `int(λx. H)(g)` becomes: `H` (with `x` the
/// integration variable) and `g`, both built; `None` refuses the rule.
pub(crate) type Residuals<'r> = dyn FnMut(Expr, Expr) -> Result<Option<Expr>, Error> + 'r;

pub(crate) struct TermBuilder<'a, 'c, 'w> {
    pub(crate) ctx: &'c Ctx<'w>,
    pub(crate) variable: Expr,
    /// The name of the rule's bound variable.
    pub(crate) bound: &'a str,
    pub(crate) names: &'a [String],
    pub(crate) bindings: &'a [Option<Expr>],
}

impl TermBuilder<'_, '_, '_> {
    fn call(&self, name: &str, arguments: &[Expr]) -> Result<Option<Expr>, Error> {
        match self.ctx.registry().function(name) {
            Some(f) => self.ctx.construct(f, arguments).map(Some),
            None => Ok(None),
        }
    }

    fn integer(&self, n: i64) -> Result<Expr, Error> {
        self.ctx.integer(Integer::from_i64(n))
    }

    /// `term` as a Cedar expression; `None` when it has no Cedar form or a
    /// residual integral is refused.
    pub(crate) fn build(
        &self,
        term: &Term,
        residuals: &mut Residuals<'_>,
    ) -> Result<Option<Expr>, Error> {
        let ctx = self.ctx;
        Ok(match term {
            Term::Variable(name) if name == self.bound => Some(self.variable),
            Term::Variable(name) => self
                .names
                .iter()
                .position(|n| n == name)
                .and_then(|i| self.bindings[i]),
            Term::Integer(n) => Some(self.integer(*n)?),
            Term::Symbol(s) if s.is("nums1", "pi") => self.call("pi", &[])?,
            Term::Symbol(s) if s.is("setname1", "Z") => self.call("Integers", &[])?,
            Term::Apply(head, arguments) => {
                let mut built = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    match self.build(argument, residuals)? {
                        Some(e) => built.push(e),
                        None => return Ok(None),
                    }
                }
                let builtin = |f: BuiltinFunction| ctx.construct_builtin(f, &built).map(Some);
                match (head.cd.as_str(), head.name.as_str(), built.as_slice()) {
                    ("arith1", "plus", [a, b]) => Some(ctx.add(*a, *b)?),
                    ("arith1", "minus", [a, b]) => {
                        Some(ctx.add(*a, ctx.multiply(self.integer(-1)?, *b)?)?)
                    }
                    ("arith1", "times", [a, b]) => Some(ctx.multiply(*a, *b)?),
                    ("arith1", "power", [a, b]) => Some(ctx.power(*a, *b)?),
                    ("arith1", "root", [a, _]) if arguments[1] == Term::Integer(2) => {
                        self.call("sqrt", &[*a])?
                    }
                    ("relation1", "neq", [_, _]) => builtin(BuiltinFunction::NotEqual)?,
                    ("relation1", "eq", [_, _]) => builtin(BuiltinFunction::Equal)?,
                    ("relation1", "gt", [_, _]) => builtin(BuiltinFunction::Greater)?,
                    ("relation1", "geq", [_, _]) => builtin(BuiltinFunction::GreaterOrEqual)?,
                    ("logic1", "or", [_, _]) => builtin(BuiltinFunction::Or)?,
                    ("set1", "in", [_, _]) => builtin(BuiltinFunction::Element)?,
                    (cd, name, [a]) => match function_name(cd, name) {
                        Some(f) => self.call(f, &[*a])?,
                        // sec, csc, cot, sech, csch, coth: Cedar's spellings.
                        None if cd == "transc1" => self.call(name, &[*a])?,
                        None => None,
                    },
                    _ => None,
                }
            }
            Term::Residual { function, argument } => {
                let Term::Apply(_, lambda) = function.as_ref() else {
                    return Ok(None);
                };
                let [Term::Bind(_, bound, body)] = lambda.as_slice() else {
                    return Ok(None);
                };
                let [bound] = bound.as_slice() else {
                    return Ok(None);
                };
                let inner = TermBuilder { bound, ..*self };
                let Some(integrand) = inner.build(body, residuals)? else {
                    return Ok(None);
                };
                let Some(at) = self.build(argument, residuals)? else {
                    return Ok(None);
                };
                residuals(integrand, at)?
            }
            _ => None,
        })
    }
}
