//! Exact identities on exponential coordinates. No construction or rewrite
//! rule is called: in a recorded step the input call is not even canonical.

pub(in crate::checkers) mod derivative;
mod morrie;
mod phase;
mod work;
mod zero;

use verin_arithmetic::{ArithmeticError, Rational};
use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, Expr, FactBits, FunctionId, NodeView, StandardDomain,
};

use super::super::gaussian::Gaussian;
use super::reading;
use super::{not_equal, split};
use crate::core::euler::{self, Linear, Side, Term, Wave};
use crate::core::euler_runtime;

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
    partial_phase: Option<Vec<Expr>>,
    quadratics: Option<Vec<(usize, Rational)>>,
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
            partial_phase: None,
            quadratics: None,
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

    // A partial angle is an independent coordinate only after restricting
    // the proof to where that exact expression has a finite value. Keeping
    // the required expressions separately prevents a contraction from
    // removing their original poles.
    fn phase_atom(&mut self, ctx: &Ctx<'_>, e: Expr, depth: usize) -> Result<bool, Error> {
        if self.total_angle(ctx, e, depth)? || phase::is_pi(ctx, e)? {
            return Ok(true);
        }
        let Some(required) = self.partial_phase.as_mut() else {
            return Ok(false);
        };
        let facts = ctx.facts(e)?;
        if !facts.is_finite_scalar() || facts.bits.contains(FactBits::HAS_SLOT_VALUE) {
            return Ok(false);
        }
        if !required.contains(&e) {
            required.push(e);
        }
        Ok(true)
    }

    fn literal(ctx: &Ctx<'_>, input: Input<'_>) -> Result<Option<Gaussian>, Error> {
        Self::literal_view(ctx, input.view(ctx)?)
    }

    fn literal_view(ctx: &Ctx<'_>, view: NodeView<'_>) -> Result<Option<Gaussian>, Error> {
        Ok(match view {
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

    /// Recognize a bounded Gaussian coefficient without assuming that
    /// every other factor of an angle is itself linear.
    fn gaussian_factor(
        ctx: &Ctx<'_>,
        e: Expr,
        remaining: &mut u8,
    ) -> Result<Option<Gaussian>, Error> {
        let Some(left) = remaining.checked_sub(1) else {
            return Ok(None);
        };
        *remaining = left;
        let view = ctx.view(e)?;
        let NodeView::Call {
            function,
            arguments,
        } = view
        else {
            return Self::literal_view(ctx, view);
        };
        let add = function == B::Add.id();
        if !add && function != B::Multiply.id() {
            return Self::literal_view(ctx, view);
        }
        let small = |z: &Gaussian| {
            [&z.real, &z.imaginary]
                .into_iter()
                .all(|q| q.numerator().bit_length().max(q.denominator().bit_length()) <= 64)
        };
        let mut value = if add { Gaussian::ZERO } else { Gaussian::ONE };
        for &arg in arguments {
            let Some(part) = Self::gaussian_factor(ctx, arg, remaining)? else {
                return Ok(None);
            };
            if !small(&part) {
                return Ok(None);
            }
            value = if add {
                value.add(&part, ctx.run())?
            } else {
                value.multiply(&part, ctx.run())?
            };
            if !small(&value) {
                return Ok(None);
            }
        }
        Ok(Some(value))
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
                let small_denominator = |q: &Rational| {
                    q.denominator()
                        .to_i64()
                        .filter(|d| *d > 0 && *d <= MAX_FREQUENCY)
                };
                let (Some(real), Some(imaginary)) =
                    (small_denominator(&q.real), small_denominator(&q.imaginary))
                else {
                    return false;
                };
                let d = real / gcd(real, imaginary) * imaginary;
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
                    if let Some(q) = Self::gaussian_factor(ctx, term, &mut 12)? {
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
                            if !self.phase_atom(ctx, term, depth + arguments.len())? {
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
            _ if composite && self.phase_atom(ctx, e, depth + 1)? => {
                Ok(Some(Linear::Basis(self.slot(Slot::Expression(e)))))
            }
            _ => Ok(None),
        }
    }

    /// Read a shared reciprocal once instead of multiplying its Laurent
    /// numerator into each intermediate denominator. Strict scalar sums
    /// and products have the same domain on both sides of distribution.
    fn common_reciprocal(ctx: &Ctx<'_>, terms: &[Expr]) -> Result<Option<Expr>, Error> {
        let [first, rest @ ..] = terms else {
            return Ok(None);
        };
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(*first)?
        else {
            return Ok(None);
        };
        if function != B::Multiply.id() {
            return Ok(None);
        }
        for &part in arguments.iter().take(12) {
            let NodeView::Call {
                function,
                arguments,
            } = ctx.view(part)?
            else {
                continue;
            };
            if function != B::Power.id()
                || !reading::integer_exponent(ctx, arguments)?.is_some_and(|n| n < 0)
            {
                continue;
            }
            let mut shared = true;
            for &term in rest {
                if term != part
                    && !matches!(ctx.view(term)?, NodeView::Call { function, arguments }
                    if function == B::Multiply.id() && arguments.contains(&part))
                {
                    shared = false;
                    break;
                }
            }
            if shared {
                return Ok(Some(part));
            }
        }
        Ok(None)
    }

    fn lower_factored(
        &mut self,
        ctx: &Ctx<'_>,
        terms: &[Expr],
        common: Expr,
        depth: usize,
    ) -> Result<Option<Term>, Error> {
        let Some(denominator) = self.lower(ctx, Input::Expr(common), depth)? else {
            return Ok(None);
        };
        let mut numerator = None;
        for &term in terms {
            let mut product = None;
            if term != common {
                let NodeView::Call { arguments, .. } = ctx.view(term)? else {
                    return Ok(None);
                };
                let mut removed = false;
                for &part in arguments {
                    if !removed && part == common {
                        removed = true;
                        continue;
                    }
                    let Some(x) = self.lower(ctx, Input::Expr(part), depth + arguments.len())?
                    else {
                        return Ok(None);
                    };
                    product = Some(match product {
                        None => x,
                        Some(y) => Term::Multiply(Box::new(y), Box::new(x)),
                    });
                }
            }
            let term = product.unwrap_or(Term::Constant(Gaussian::ONE));
            numerator = Some(match numerator {
                None => term,
                Some(y) => Term::Add(Box::new(y), Box::new(term)),
            });
        }
        Ok(numerator.map(|n| Term::Multiply(Box::new(n), Box::new(denominator))))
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
            // Treat pi as an exact finite scalar without assuming any
            // algebraic relation between that scalar and a phase slot.
            NodeView::Call { arguments: [], .. }
                if self.partial_phase.is_some()
                    && let Input::Expr(e) = input
                    && phase::is_pi(ctx, e)? =>
            {
                Ok(Some(Term::Symbol(self.slot(Slot::Expression(e)))))
            }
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
                if self.quadratics.is_some()
                    && let Input::Expr(e) = input
                    && let Some(q) = zero::quadratic(ctx, arguments)?
                {
                    let slot = self.slot(Slot::Expression(e));
                    if let Some(relations) = &mut self.quadratics
                        && !relations.iter().any(|&(i, _)| i == slot)
                    {
                        relations.push((slot, q));
                    }
                    return Ok(Some(Term::Symbol(slot)));
                }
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
                if self.composite_angles
                    && function == B::Add.id()
                    && (3..=16).contains(&arguments.len())
                    && let Some(common) = Self::common_reciprocal(ctx, arguments)?
                {
                    return self.lower_factored(ctx, arguments, common, depth + arguments.len());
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
                if self.quadratics.is_some()
                    && let Some(translated) = phase::translate(self, ctx, &w, arg, depth + 1)?
                {
                    return Ok(Some(translated));
                }
                // A circular phase and its hyperbolic quarter-turn can use
                // the same composite coordinate. The runtime checker still
                // compares both denominator and reciprocal restrictions.
                // Keep general exponential and derivative checks affine.
                let composite = self.composite_angles
                    && (self.quadratics.is_some()
                        || matches!(w, Wave::Sin | Wave::Cos | Wave::Tan | Wave::Tanh));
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

/// The formal Euler coordinates of a literal radian angle can have zeros
/// at points which do not represent that angle. On a closed expression,
/// prove definedness before checking equality on the common domain, rather
/// than proving that the same rational functions have identical poles on
/// the *whole* coordinate space.
fn closed_total(ctx: &Ctx<'_>, input: Input<'_>, left: &mut usize) -> Result<bool, Error> {
    if *left == 0 {
        return Ok(false);
    }
    *left -= 1;
    Ok(match input.view(ctx)? {
        NodeView::Integer(_) | NodeView::Rational(_) => true,
        NodeView::Call {
            function,
            arguments,
        } if [B::Add.id(), B::Multiply.id()].contains(&function) => {
            for &arg in arguments {
                if !closed_total(ctx, Input::Expr(arg), left)? {
                    return Ok(false);
                }
            }
            true
        }
        NodeView::Call {
            function,
            arguments: &[angle],
        } if [B::Sin.id(), B::Cos.id(), B::Tan.id()].contains(&function) => {
            // Cosine has no zero at any rational number (π is irrational).
            rational_nonzero(ctx, angle)?.is_some()
        }
        NodeView::Call {
            function,
            arguments,
        } if function == B::Power.id() => match reading::integer_exponent(ctx, arguments)? {
            Some(n) if n > 0 => closed_total(ctx, Input::Expr(arguments[0]), left)?,
            Some(n) if n < 0 => closed_nonzero(ctx, arguments[0], left)?,
            _ => false,
        },
        _ => false,
    })
}

fn rational_nonzero(ctx: &Ctx<'_>, e: Expr) -> Result<Option<bool>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(z) => Some(!z.is_zero()),
        NodeView::Rational(q) => Some(!q.is_zero()),
        _ => None,
    })
}

fn closed_nonzero(ctx: &Ctx<'_>, e: Expr, left: &mut usize) -> Result<bool, Error> {
    if *left == 0 {
        return Ok(false);
    }
    *left -= 1;
    if let Some(nonzero) = rational_nonzero(ctx, e)? {
        return Ok(nonzero);
    }
    match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments: &[angle],
        } if function == B::Cos.id() => Ok(rational_nonzero(ctx, angle)?.is_some()),
        NodeView::Call {
            function,
            arguments: &[angle],
        } if function == B::Sin.id() => {
            // The only rational zero of sine is 0.
            Ok(rational_nonzero(ctx, angle)? == Some(true))
        }
        NodeView::Call {
            function,
            arguments,
        } if function == B::Multiply.id() => {
            for &arg in arguments {
                if !closed_nonzero(ctx, arg, left)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn exact(
    ctx: &Ctx<'_>,
    left: Input<'_>,
    right: Input<'_>,
    lg: &[Expr],
    rg: &[Expr],
) -> Result<bool, Error> {
    exact_with_phases(ctx, left, right, lg, rg, false)
}

fn exact_with_phases(
    ctx: &Ctx<'_>,
    left: Input<'_>,
    right: Input<'_>,
    lg: &[Expr],
    rg: &[Expr],
    partial: bool,
) -> Result<bool, Error> {
    let mut c = Coordinates::new(ctx);
    c.composite_angles = true;
    c.partial_phase = partial.then(Vec::new);
    let Some(l) = c.side(ctx, left, lg, rg)? else {
        return Ok(false);
    };
    let required_left = c.partial_phase.as_mut().map(std::mem::take);
    let Some(r) = c.side(ctx, right, rg, lg)? else {
        return Ok(false);
    };
    if let (Some(l), Some(r)) = (required_left, c.partial_phase.as_ref())
        && (l.len() != r.len() || !l.iter().all(|e| r.contains(e)))
    {
        return Ok(false);
    }
    if !c.waves {
        return Ok(false);
    }
    let width = 3 * (c.symbols.len() + 1);
    let d = Gaussian::from_i64(c.denominator);
    let mut remaining = MAX_NODES;
    let verdict = if let Side::Value(term) = &l
        && c.symbols.is_empty()
        && lg.is_empty()
        && rg.is_empty()
        && closed_total(ctx, left, &mut remaining)?
        && closed_total(ctx, right, &mut remaining)?
    {
        euler::agrees(width, &d, term, &r, ctx.run())
    } else {
        euler_runtime::proves(width, &d, &l, &r, ctx.run())
    };
    match verdict {
        Ok(answer) => Ok(answer),
        Err(ArithmeticError::Interrupted(i)) => Err(i.into()),
        Err(_) => Ok(false),
    }
}

pub(in crate::checkers) fn zero_identity(
    ctx: &Ctx<'_>,
    left: Expr,
    right: Expr,
) -> Result<bool, Error> {
    match zero::shortcut(ctx, left, right)? {
        Some(answer) => Ok(answer),
        None => identity(ctx, left, right),
    }
}

pub(in crate::checkers) fn identity(ctx: &Ctx<'_>, left: Expr, right: Expr) -> Result<bool, Error> {
    if morrie::identity(ctx, left, right)? {
        return Ok(true);
    }
    let (l, lg) = split(ctx, left)?;
    let (r, rg) = split(ctx, right)?;
    exact_with_phases(ctx, Input::Expr(l), Input::Expr(r), &lg, &rg, true)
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
