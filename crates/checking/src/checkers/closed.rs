//! Trusted DAG → checker tree adapter. Like `lean::terms`, number handles
//! name exact literals and repeated opaque expressions get the same ID.
//! Here guards and ordered branches are explicit, and opaque atoms have no
//! assumed value or domain. The adapter never samples or calls the engine.

use verin_arithmetic::Rational;
use verin_kernel::NodeView;
use verin_kernel::{BuiltinFunction as B, ConstructionStep, Ctx, Error, Expr, FunctionId};

use super::gaussian::{Gaussian, rational_root};
use crate::core::closed::{Exact, Kind, Op, Property, Relation, eval, eval_property};
use crate::scalars::AtomTable;

pub(super) enum Request<'a> {
    Equation(&'a [Expr], Option<Expr>, Expr, Expr),
    Assume(Expr, Expr, Expr),
    Step(&'a [Expr], &'a ConstructionStep),
    Value(&'a Gaussian, Expr),
}

const DEPTH: usize = 64;

#[derive(Clone, Copy)]
enum Position {
    Value,
    Guard,
    Branch,
}
use Position::{Branch, Guard, Value};

struct Tree<'a, 'w> {
    ctx: &'a Ctx<'w>,
    literals: Vec<Rational>,
    atoms: AtomTable,
    remaining: usize,
    refused: bool,
}

fn select(c: Kind, a: Kind, b: Kind) -> Kind {
    Kind::Select(Box::new(c), Box::new(a), Box::new(b))
}

fn binary(op: Op, a: Kind, b: Kind) -> Kind {
    Kind::Binary(op, Box::new(a), Box::new(b))
}

impl<'a, 'w> Tree<'a, 'w> {
    fn new(ctx: &'a Ctx<'w>) -> Self {
        Self {
            ctx,
            literals: Vec::new(),
            atoms: AtomTable::default(),
            remaining: 8192,
            refused: false,
        }
    }

    fn literal(&mut self, q: Rational) -> Kind {
        let i = self.literals.len();
        self.literals.push(q);
        Kind::Literal(i)
    }

    fn opaque(&mut self, handle: Option<Expr>) -> Kind {
        match handle {
            Some(e) => Kind::Atom(self.atoms.intern(e)),
            None => Kind::Atom(usize::MAX), // the single raw head of a step
        }
    }

    // Budget exhaustion refuses the entire check, even in an unselected arm.
    fn refuse(&mut self) -> Kind {
        self.refused = true;
        Kind::Undefined
    }

    fn read(&mut self, e: Expr, depth: usize, position: Position) -> Result<Kind, Error> {
        if self.refused || depth == 0 || self.remaining == 0 {
            return Ok(self.refuse());
        }
        self.remaining -= 1;
        self.ctx.check()?;
        Ok(match self.ctx.view(e)? {
            NodeView::Integer(n) => self.literal(Rational::from_integer(n.clone())),
            NodeView::Rational(q) => self.literal(q.clone()),
            NodeView::Call {
                function,
                arguments,
            } => self.call(Some(e), function, arguments, depth - 1, position)?,
            NodeView::Guarded { value, conditions } => select(
                self.all(conditions, depth - 1, Guard)?,
                self.read(value, depth - 1, position)?,
                match position {
                    Value | Branch => Kind::Undefined,
                    Guard => Kind::Boolean(false),
                },
            ),
            _ => self.opaque(Some(e)),
        })
    }

    fn all(&mut self, args: &[Expr], depth: usize, position: Position) -> Result<Kind, Error> {
        if args.len() > depth {
            return Ok(self.refuse());
        }
        let mut rest = Kind::Boolean(true);
        for &arg in args.iter().rev() {
            rest = select(
                self.read(arg, depth - args.len(), position)?,
                rest,
                Kind::Boolean(false),
            );
        }
        Ok(rest)
    }

    fn call(
        &mut self,
        handle: Option<Expr>,
        f: FunctionId,
        args: &[Expr],
        depth: usize,
        position: Position,
    ) -> Result<Kind, Error> {
        let is = |b: B| f == b.id();
        if args.len() > depth {
            return Ok(self.refuse());
        }
        let child = depth - args.len();
        if is(B::Add) || is(B::Multiply) {
            let sum = is(B::Add);
            let mut acc = self.literal(if sum { Rational::ZERO } else { Rational::ONE });
            for &arg in args {
                acc = binary(
                    if sum { Op::Add } else { Op::Multiply },
                    acc,
                    self.read(arg, child, Value)?,
                );
            }
            return Ok(acc);
        }
        if is(B::Piecewise) && args.len().is_multiple_of(2) {
            let mut rest = Kind::Undefined;
            for pair in args.as_chunks::<2>().0.iter().rev() {
                rest = select(
                    self.read(pair[1], child, Branch)?,
                    self.read(pair[0], child, Value)?,
                    rest,
                );
            }
            return Ok(rest);
        }
        if is(B::And) {
            return self.all(args, depth, position);
        }
        // Below the other connectives an undefined part is not a false one:
        // its negation would hold.
        let position = match position {
            Guard if is(B::Or) || is(B::Not) || is(B::Implies) => Branch,
            other => other,
        };
        if is(B::Or) {
            let mut rest = Kind::Boolean(false);
            for &arg in args.iter().rev() {
                rest = select(self.read(arg, child, position)?, Kind::Boolean(true), rest);
            }
            return Ok(rest);
        }
        Ok(match args {
            [] if is(B::True) || is(B::False) => Kind::Boolean(is(B::True)),
            &[c] if is(B::Not) => select(
                self.read(c, child, position)?,
                Kind::Boolean(false),
                Kind::Boolean(true),
            ),
            &[c, d] if is(B::Implies) => select(
                self.read(c, child, position)?,
                self.read(d, child, position)?,
                Kind::Boolean(true),
            ),
            &[x, y] if is(B::Power) => {
                let a = self.read(x, child, Value)?;
                let b = self.read(y, child, Value)?;
                binary(Op::Power(self.proposal(&a, &b)?), a, b)
            }
            &[x, y] => {
                let rel = if is(B::Equal) {
                    Relation::Equal
                } else if is(B::NotEqual) {
                    Relation::NotEqual
                } else if is(B::Less) || is(B::Greater) {
                    Relation::Less
                } else if is(B::LessOrEqual) || is(B::GreaterOrEqual) {
                    Relation::LessEqual
                } else {
                    return Ok(self.opaque(handle));
                };
                let (x, y) = if is(B::Greater) || is(B::GreaterOrEqual) {
                    (y, x)
                } else {
                    (x, y)
                };
                binary(
                    Op::Compare(rel, matches!(position, Branch)),
                    self.read(x, child, Value)?,
                    self.read(y, child, Value)?,
                )
            }
            _ => self.opaque(handle),
        })
    }

    // Native search is untrusted. The extracted core checks the candidate
    // against the evaluated base and exponent before using it.
    fn proposal(&self, a: &Kind, b: &Kind) -> Result<Option<Rational>, Error> {
        let run = self.ctx.run();
        if !self.refused
            && let Exact::Number(y) = eval(b, &self.literals, run)?
            && y.is_real()
            && let Some(q @ 2..=64) = y.real.denominator().to_i64()
            && let Exact::Number(x) = eval(a, &self.literals, run)?
            && x.is_real()
            && !x.is_zero()
        {
            return rational_root(&x.real.abs(), q as u32, run);
        }
        Ok(None)
    }
}

pub(super) fn evaluate(ctx: &Ctx<'_>, e: Expr) -> Result<Exact, Error> {
    evaluate_at(ctx, e, Value)
}

pub(super) fn guard(ctx: &Ctx<'_>, e: Expr) -> Result<Exact, Error> {
    evaluate_at(ctx, e, Guard)
}

fn evaluate_at(ctx: &Ctx<'_>, e: Expr, position: Position) -> Result<Exact, Error> {
    let mut tree = Tree::new(ctx);
    let expr = tree.read(e, DEPTH, position)?;
    if tree.refused {
        return Ok(Exact::Unknown);
    }
    Ok(eval(&expr, &tree.literals, ctx.run())?)
}

pub(super) fn proves(ctx: &Ctx<'_>, request: &Request<'_>) -> Result<bool, Error> {
    let mut t = Tree::new(ctx);
    let property = match *request {
        Request::Equation(guards, given, a, b) => {
            let mut c = t.all(guards, DEPTH, Guard)?;
            if let Some(e) = given {
                c = select(c, t.read(e, DEPTH, Guard)?, Kind::Boolean(false));
            }
            Property::Equation(c, t.read(a, DEPTH, Value)?, t.read(b, DEPTH, Value)?)
        }
        Request::Assume(c, a, b) => Property::Assume(
            t.read(c, DEPTH, Guard)?,
            t.read(a, DEPTH, Value)?,
            t.read(b, DEPTH, Value)?,
        ),
        Request::Step(conditions, step) => Property::Step(
            t.all(conditions, DEPTH, Guard)?,
            t.call(None, step.function, &step.arguments, DEPTH, Value)?,
            t.read(step.output, DEPTH, Value)?,
        ),
        Request::Value(x, e) => Property::Value(x.clone(), t.read(e, DEPTH, Value)?),
    };
    Ok(!t.refused && eval_property(&property, &t.literals, ctx.run())?)
}

pub(super) fn finite_jet(
    ctx: &Ctx<'_>,
    e: &crate::core::jet::Germ,
    result: Expr,
) -> Result<bool, Error> {
    let mut t = Tree::new(ctx);
    let answer = t.read(result, DEPTH, Value)?;
    if t.refused {
        return Ok(false);
    }
    match crate::core::jet::finite(e, &answer, &t.literals, ctx.run()) {
        Err(verin_arithmetic::ArithmeticError::NotDetermined) => Ok(false),
        v => Ok(v?),
    }
}

/// The solutions adapter reserves the initial atom slots for simultaneous
/// substitution. Never hide a use of an unknown in an opaque subtree.
pub(super) struct SolutionTrees {
    pub values: Vec<Kind>,
    pub literals: Vec<Rational>,
    pub width: usize,
}
pub(super) fn solution_trees(
    ctx: &Ctx<'_>,
    unknowns: &[Expr],
    args: &[Expr],
) -> Result<Option<SolutionTrees>, Error> {
    let mut tree = Tree::new(ctx);
    tree.remaining = 1024;
    for (i, &u) in unknowns.iter().enumerate() {
        if tree.atoms.intern(u) != i {
            return Ok(None);
        }
    }
    let mut values = Vec::new();
    for &e in args {
        values.push(tree.read(e, DEPTH, Value)?);
    }
    if tree.refused {
        return Ok(None);
    }
    let width = tree.atoms.len();
    for i in 0..width {
        let e = tree.atoms.handle(i);
        if !matches!(ctx.view(e)?, NodeView::Symbol(_)) || !crate::scalars::finite_symbol(ctx, e)? {
            return Ok(None);
        }
    }
    Ok(Some(SolutionTrees {
        values,
        literals: tree.literals,
        width,
    }))
}
