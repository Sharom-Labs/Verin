//! Exact identities on exponential coordinates. No construction or rewrite
//! rule is called: in a recorded step the input call is not even canonical.

pub(in crate::checkers) mod derivative;

use verin_arithmetic::{ArithmeticError, Rational};
use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, Expr, FactBits, FunctionId, NodeView, StandardDomain,
};

use super::super::gaussian::Gaussian;
use super::reading;
use super::{not_equal, split};
use crate::core::euler::{self, Linear, Side, Term, Wave};

// Limits on this optional fast check: leave larger expressions to the
// existing fallback. The polynomial reader has its own term limits.
const MAX_DEPTH: usize = 64;
const MAX_NODES: usize = 2048;
const MAX_FREQUENCY: i64 = 4096;

#[derive(Clone, Copy)]
enum Input<'a> {
    Expr(Expr),
    Call(FunctionId, &'a [Expr]),
}

impl<'input> Input<'input> {
    fn view<'a, 'w>(self, ctx: &Ctx<'w>) -> Result<NodeView<'a>, Error>
    where
        'input: 'a,
        'w: 'a,
    {
        match self {
            Self::Expr(e) => ctx.view(e),
            Self::Call(function, arguments) => Ok(NodeView::Call {
                function,
                arguments,
            }),
        }
    }
}

#[derive(PartialEq, Eq)]
enum Slot {
    Expression(Expr),
    Product(Vec<Expr>),
}

struct Coordinates {
    symbols: Vec<Slot>,
    composite_angles: bool,
    denominator: i64,
    remaining: usize,
    waves: bool,
    hyperbolic: [Option<FunctionId>; 3],
}

fn finite_symbol(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    let facts = ctx.stored_facts(e)?;
    Ok(facts.domain.shape.is_none()
        && !facts.bits.contains(FactBits::HAS_SLOT_VALUE)
        && facts.domain.standard.contains(StandardDomain::COMPLEXES))
}

fn gcd(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

impl Coordinates {
    fn new(ctx: &Ctx<'_>) -> Self {
        Self {
            symbols: Vec::new(),
            composite_angles: false,
            waves: false,
            denominator: 1,
            remaining: MAX_NODES,
            hyperbolic: ["sinh", "cosh", "tanh"].map(|name| ctx.registry().function(name)),
        }
    }

    fn wave(&self, id: FunctionId) -> Option<Wave> {
        if id == B::Exp.id() {
            Some(Wave::Exp)
        } else if id == B::Sin.id() {
            Some(Wave::Sin)
        } else if id == B::Cos.id() {
            Some(Wave::Cos)
        } else if id == B::Tan.id() {
            Some(Wave::Tan)
        } else if Some(id) == self.hyperbolic[0] {
            Some(Wave::Sinh)
        } else if Some(id) == self.hyperbolic[1] {
            Some(Wave::Cosh)
        } else if Some(id) == self.hyperbolic[2] {
            Some(Wave::Tanh)
        } else {
            None
        }
    }

    fn visit(&mut self, depth: usize) -> bool {
        if depth >= MAX_DEPTH || self.remaining == 0 {
            return false;
        }
        self.remaining -= 1;
        true
    }

    fn symbol(&mut self, ctx: &Ctx<'_>, input: Input<'_>) -> Result<Option<usize>, Error> {
        let Input::Expr(e) = input else {
            return Ok(None);
        };
        if !finite_symbol(ctx, e)? {
            return Ok(None);
        }
        Ok(Some(self.slot(Slot::Expression(e))))
    }

    fn slot(&mut self, key: Slot) -> usize {
        if let Some(i) = self.symbols.iter().position(|slot| *slot == key) {
            return i + 1;
        }
        self.symbols.push(key);
        self.symbols.len()
    }

    fn find_expression(&self, e: Expr) -> Option<usize> {
        self.symbols
            .iter()
            .position(|slot| *slot == Slot::Expression(e))
    }

    // An opaque angle is a coordinate substitution, not an asserted
    // identity about the angle. Require a total finite scalar expression:
    // arbitrary atoms with poles could disappear during a contraction.
    fn total_angle(&mut self, ctx: &Ctx<'_>, e: Expr, depth: usize) -> Result<bool, Error> {
        if !self.visit(depth) {
            return Ok(false);
        }
        let children = match ctx.view(e)? {
            NodeView::Integer(_) | NodeView::Rational(_) => return Ok(true),
            NodeView::Symbol(_) => return finite_symbol(ctx, e),
            NodeView::Call {
                function,
                arguments,
            } if [B::Add, B::Multiply, B::Sin, B::Cos, B::Exp]
                .iter()
                .any(|b| b.id() == function) =>
            {
                arguments
            }
            NodeView::Call {
                function,
                arguments,
            } if function == B::Power.id()
                && reading::integer_exponent(ctx, arguments)?.is_some_and(|k| k > 0) =>
            {
                &arguments[..1]
            }
            _ => return Ok(false),
        };
        for &child in children {
            if !self.total_angle(ctx, child, depth + 1)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn literal(ctx: &Ctx<'_>, input: Input<'_>) -> Result<Option<Gaussian>, Error> {
        Ok(match input.view(ctx)? {
            NodeView::Integer(n) => Some(Gaussian::real(Rational::from_integer(n.clone()))),
            NodeView::Rational(q) => Some(Gaussian::real(q.clone())),
            NodeView::Call {
                function,
                arguments,
            } if function == B::Power.id() && reading::is_imaginary_unit(ctx, arguments)? => {
                Some(Gaussian::UNIT)
            }
            _ => None,
        })
    }

    // Products accumulate denominators along a path, sums take their lcm.
    // This is only a proposal: the extracted reader rejects fractional modes.
    fn propose(&mut self, x: &Linear, path: i64) -> bool {
        match x {
            Linear::Basis(_) => {
                self.denominator = self.denominator / gcd(self.denominator, path) * path;
                self.denominator <= MAX_FREQUENCY
            }
            Linear::Sum(a, b) => self.propose(a, path) && self.propose(b, path),
            Linear::Scale(q, a) => {
                // Literals are rational or I (both denominators one for I).
                let Some(d) = q
                    .real
                    .denominator()
                    .to_i64()
                    .filter(|d| *d > 0 && *d <= MAX_FREQUENCY)
                else {
                    return false;
                };
                path * d <= MAX_FREQUENCY && self.propose(a, path * d)
            }
        }
    }

    fn linear(
        &mut self,
        ctx: &Ctx<'_>,
        e: Expr,
        depth: usize,
        composite: bool,
    ) -> Result<Option<Linear>, Error> {
        if !self.visit(depth) {
            return Ok(None);
        }
        if let Some(q) = Self::literal(ctx, Input::Expr(e))? {
            return Ok(Some(Linear::Scale(q, Box::new(Linear::Basis(0)))));
        }
        match ctx.view(e)? {
            NodeView::Symbol(_) => Ok(self.symbol(ctx, Input::Expr(e))?.map(Linear::Basis)),
            NodeView::Call {
                function,
                arguments,
            } if function == B::Add.id() => {
                if depth + arguments.len() > MAX_DEPTH {
                    return Ok(None);
                }
                let mut sum = None;
                for &term in arguments {
                    let Some(x) = self.linear(ctx, term, depth + arguments.len(), composite)?
                    else {
                        return Ok(None);
                    };
                    sum = Some(match sum {
                        None => x,
                        Some(y) => Linear::Sum(Box::new(y), Box::new(x)),
                    });
                }
                Ok(sum)
            }
            NodeView::Call {
                function,
                arguments,
            } if function == B::Multiply.id() => {
                if depth + arguments.len() > MAX_DEPTH {
                    return Ok(None);
                }
                let mut first = None;
                let mut others = Vec::new();
                let mut factors = Vec::new();
                for &term in arguments {
                    if let Some(q) = Self::literal(ctx, Input::Expr(term))? {
                        factors.push(q);
                    } else if first.is_none() {
                        first = Some(term);
                    } else if composite {
                        others.push(term);
                    } else {
                        return Ok(None);
                    }
                }
                let mut x = match first {
                    None => Linear::Basis(0),
                    Some(term) if others.is_empty() => {
                        let Some(x) = self.linear(ctx, term, depth + arguments.len(), composite)?
                        else {
                            return Ok(None);
                        };
                        x
                    }
                    Some(first) => {
                        others.insert(0, first);
                        for &term in &others {
                            if !self.total_angle(ctx, term, depth + arguments.len())? {
                                return Ok(None);
                            }
                        }
                        // The canonical factor order survives removal of
                        // the coefficient. A different order is only a
                        // different (independent) coordinate, not a proof.
                        Linear::Basis(self.slot(Slot::Product(others)))
                    }
                };
                for q in factors {
                    x = Linear::Scale(q, Box::new(x));
                }
                Ok(Some(x))
            }
            _ if composite && self.total_angle(ctx, e, depth + 1)? => {
                Ok(Some(Linear::Basis(self.slot(Slot::Expression(e)))))
            }
            _ => Ok(None),
        }
    }

    fn lower(
        &mut self,
        ctx: &Ctx<'_>,
        input: Input<'_>,
        depth: usize,
    ) -> Result<Option<Term>, Error> {
        if !self.visit(depth) {
            return Ok(None);
        }
        if let Some(q) = Self::literal(ctx, input)? {
            return Ok(Some(Term::Constant(q)));
        }
        match input.view(ctx)? {
            NodeView::Symbol(_) => Ok(self.symbol(ctx, input)?.map(Term::Symbol)),
            // Construction spells exp(1) as E (`Verin.Rules.expOne`).
            NodeView::Call {
                function,
                arguments: [],
            } if super::super::has_name(ctx, function, "E") => {
                self.waves = true;
                Ok(Some(Term::Wave(Wave::Exp, Linear::Basis(0))))
            }
            NodeView::Call {
                function,
                arguments,
            } if function == B::Power.id() => {
                let Some(k) = reading::integer_exponent(ctx, arguments)? else {
                    return Ok(None);
                };
                Ok(self
                    .lower(ctx, Input::Expr(arguments[0]), depth + 1)?
                    .map(|x| Term::Power(Box::new(x), k)))
            }
            NodeView::Call {
                function,
                arguments,
            } if function == B::Add.id() || function == B::Multiply.id() => {
                if depth + arguments.len() > MAX_DEPTH {
                    return Ok(None);
                }
                let mut out = None;
                for &arg in arguments {
                    let Some(x) = self.lower(ctx, Input::Expr(arg), depth + arguments.len())?
                    else {
                        return Ok(None);
                    };
                    out = Some(match out {
                        None => x,
                        Some(y) if function == B::Add.id() => Term::Add(Box::new(y), Box::new(x)),
                        Some(y) => Term::Multiply(Box::new(y), Box::new(x)),
                    });
                }
                Ok(out)
            }
            // Only a derivative source can have registered log slots.
            NodeView::Call { function, .. } if function == B::Log.id() => {
                let Input::Expr(e) = input else {
                    return Ok(None);
                };
                Ok(self.find_expression(e).map(|i| Term::Symbol(i + 1)))
            }
            NodeView::Call {
                function,
                arguments: &[arg],
            } => {
                let Some(w) = self.wave(function) else {
                    let definition = ctx
                        .registry()
                        .property_key("elementary_definition")
                        .and_then(|key| ctx.property(function, key));
                    if let Some(verin_kernel::PropertyValue::Native(define)) = definition {
                        // The head denotes its registered definition. The
                        // extracted checker still checks the lowered identity.
                        return match define(ctx, &[verin_kernel::Value::Expr(arg)]) {
                            Ok(verin_kernel::Value::Expr(e)) => {
                                self.lower(ctx, Input::Expr(e), depth + 1)
                            }
                            Err(error)
                                if matches!(
                                    error.kind,
                                    verin_kernel::ErrorKind::Undefined { .. }
                                ) =>
                            {
                                Ok(None)
                            }
                            Err(error) => Err(error),
                            _ => Ok(None),
                        };
                    }
                    return Ok(None);
                };
                // The exact circular identities can substitute any total
                // finite angle; keep the exponential and derivative
                // readers' affine restrictions.
                let composite = self.composite_angles && matches!(w, Wave::Sin | Wave::Cos);
                let Some(x) = self.linear(ctx, arg, depth + 1, composite)? else {
                    // Only derivative sources register non-affine arguments.
                    return Ok(self
                        .find_expression(arg)
                        .map(|i| Term::Wave(w, Linear::Basis(i + 1))));
                };
                self.waves = true;
                Ok(self.propose(&x, 1).then_some(Term::Wave(w, x)))
            }
            _ => Ok(None),
        }
    }

    fn side(
        &mut self,
        ctx: &Ctx<'_>,
        input: Input<'_>,
        own: &[Expr],
        other: &[Expr],
    ) -> Result<Option<Side>, Error> {
        let Some(e) = self.lower(ctx, input, 0)? else {
            return Ok(None);
        };
        if own.len() > MAX_DEPTH {
            return Ok(None);
        }
        let mut s = Side::Value(e);
        for &g in own {
            if other.contains(&g) {
                continue;
            }
            let Some((a, b)) = not_equal(ctx, g)? else {
                return Ok(None);
            };
            let (Some(l), Some(r)) = (
                self.lower(ctx, Input::Expr(a), 0)?,
                self.lower(ctx, Input::Expr(b), 0)?,
            ) else {
                return Ok(None);
            };
            s = Side::UnlessEqual(Box::new(s), l, r);
        }
        Ok(Some(s))
    }
}

fn exact(
    ctx: &Ctx<'_>,
    left: Input<'_>,
    right: Input<'_>,
    lg: &[Expr],
    rg: &[Expr],
) -> Result<bool, Error> {
    let mut c = Coordinates::new(ctx);
    c.composite_angles = true;
    let (Some(l), Some(r)) = (c.side(ctx, left, lg, rg)?, c.side(ctx, right, rg, lg)?) else {
        return Ok(false);
    };
    if !c.waves {
        return Ok(false);
    }
    match euler::proves(
        3 * (c.symbols.len() + 1),
        &Gaussian::from_i64(c.denominator),
        &l,
        &r,
        ctx.run(),
    ) {
        Ok(answer) => Ok(answer),
        Err(ArithmeticError::Interrupted(i)) => Err(i.into()),
        Err(_) => Ok(false),
    }
}

pub(in crate::checkers) fn identity(ctx: &Ctx<'_>, left: Expr, right: Expr) -> Result<bool, Error> {
    let (l, lg) = split(ctx, left)?;
    let (r, rg) = split(ctx, right)?;
    exact(ctx, Input::Expr(l), Input::Expr(r), &lg, &rg)
}

pub(in crate::checkers) fn step(
    ctx: &Ctx<'_>,
    function: FunctionId,
    arguments: &[Expr],
    output: Expr,
) -> Result<bool, Error> {
    let (r, rg) = split(ctx, output)?;
    // Proving an unconditional equality with the same holes also proves
    // the step under its recorded conditions, without trusting them.
    exact(
        ctx,
        Input::Call(function, arguments),
        Input::Expr(r),
        &[],
        &rg,
    )
}
