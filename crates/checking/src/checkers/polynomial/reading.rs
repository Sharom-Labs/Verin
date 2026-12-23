//! Reading expressions as ratios of reference polynomials over the
//! Gaussian rationals. Everything but numbers, `I` (`(-1)^(1/2)`), sums,
//! products, and integer powers is an opaque atom, keyed by its canonical
//! handle.

use verin_arithmetic::Rational;
use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, IdMap, IdSet, NodeView};

use super::super::gaussian::Gaussian;
use super::arithmetic::{Polynomial, ReadingPolynomials};
use crate::core::closed::{Kind, Op};
use crate::core::reading::{self, Fraction, Restrictions};
use crate::scalars::AtomTable;

/// The atoms of some expressions, in first-seen order.
pub(crate) struct Atoms {
    pub list: Vec<Expr>,
    index: IdMap<Expr, usize>,
    reciprocal_powers: bool,
}

/// `numerator / denominator`, defined where every `nonzero` polynomial and
/// the denominator are nonzero.
#[derive(Clone, Debug)]
pub(crate) struct Reading {
    pub numerator: Polynomial,
    pub denominator: Polynomial,
    pub nonzero: Vec<Polynomial>,
}

const MAXIMUM_EXPONENT: u64 = 4096;

impl Atoms {
    /// Whether all atoms are independent symbols, so a nonzero polynomial
    /// in them cannot vanish identically.
    pub(crate) fn only_symbols(&self, ctx: &Ctx<'_>) -> Result<bool, Error> {
        for &atom in &self.list {
            if !matches!(ctx.view(atom)?, NodeView::Symbol(_)) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(crate) fn of(ctx: &Ctx<'_>, roots: &[Expr]) -> Result<Atoms, Error> {
        Self::discover(ctx, roots, false)
    }

    /// A value proof on the caller's already-checked domain may read
    /// `base^(-q)` as the reciprocal of `base^q` for positive rational q.
    pub(super) fn with_reciprocal_powers(ctx: &Ctx<'_>, roots: &[Expr]) -> Result<Atoms, Error> {
        Self::discover(ctx, roots, true)
    }

    fn discover(ctx: &Ctx<'_>, roots: &[Expr], reciprocal_powers: bool) -> Result<Atoms, Error> {
        let mut atoms = Atoms {
            list: Vec::new(),
            index: IdMap::default(),
            reciprocal_powers,
        };
        let mut seen = IdSet::default();
        let mut pending = roots.to_vec();
        while let Some(e) = pending.pop() {
            if !seen.insert(e) {
                continue;
            }
            match ctx.view(e)? {
                NodeView::Integer(_) | NodeView::Rational(_) => {}
                NodeView::Call {
                    function,
                    arguments,
                } if is_arithmetic(function) => {
                    if function == BuiltinFunction::Power.id()
                        && integer_exponent(ctx, arguments)?.is_none()
                    {
                        if reciprocal_powers
                            && let Some(positive) = reciprocal_base(ctx, arguments)?
                        {
                            pending.push(positive);
                        } else if !is_imaginary_unit(ctx, arguments)? {
                            atoms.insert(e);
                        }
                    } else if function == BuiltinFunction::Power.id() {
                        pending.push(arguments[0]);
                    } else {
                        pending.extend_from_slice(arguments);
                    }
                }
                _ => atoms.insert(e),
            }
        }
        Ok(atoms)
    }

    fn insert(&mut self, e: Expr) {
        if !self.index.contains_key(&e) {
            self.index.insert(e, self.list.len());
            self.list.push(e);
        }
    }

    /// `e` as a fraction, or `None` when it is too large to read here or
    /// has an atom these atoms lack.
    pub(crate) fn read(&self, ctx: &Ctx<'_>, e: Expr) -> Result<Option<Reading>, Error> {
        let mut tree = Tree {
            ctx,
            atoms: TreeAtoms::Known(self),
            literals: Vec::new(),
            remaining: 8192,
        };
        let Some(e) = tree.lower(e, 128)? else {
            return Ok(None);
        };
        Ok(reading::read(
            &ReadingPolynomials(self.list.len()),
            &e,
            &tree.literals,
            ctx.run(),
        )?
        .map(flatten))
    }

    /// Whether an atom other than `variable` itself mentions `variable`:
    /// `x^5000` (too large to read), `sin(x)`, `f(x)`. Such an atom is
    /// not independent of `variable`, so a reading in `variable` must not
    /// treat it as a coefficient (B8 in docs/design/checker-extraction.md).
    pub(crate) fn hides(&self, ctx: &Ctx<'_>, variable: Expr) -> Result<bool, Error> {
        for &atom in &self.list {
            // A symbol mentions only itself.
            if atom == variable || matches!(ctx.view(atom)?, NodeView::Symbol(_)) {
                continue;
            }
            if mentions(ctx, atom, variable)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether an atom with a domain of its own (`log(y)`, not a symbol)
    /// occurs in `e` but cancels out of its reading `read`: `e` is then
    /// undefined where that atom is, which the polynomial no longer shows
    /// (B11 in docs/design/checker-extraction.md).
    fn cancels_atom(&self, ctx: &Ctx<'_>, e: Expr, read: &Polynomial) -> Result<bool, Error> {
        let mut only_symbols = true;
        for &atom in &self.list {
            only_symbols &= matches!(ctx.view(atom)?, NodeView::Symbol(_));
        }
        if only_symbols {
            return Ok(false);
        }
        for &atom in &Atoms::of(ctx, &[e])?.list {
            if matches!(ctx.view(atom)?, NodeView::Symbol(_)) {
                continue;
            }
            let survives = self
                .index_of(atom)
                .and_then(|index| read.degree_in(index))
                .is_some_and(|degree| degree > 0);
            if !survives {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The index of atom `e`, if it is one.
    pub(crate) fn index_of(&self, e: Expr) -> Option<usize> {
        self.index.get(&e).copied()
    }

    /// `e` as a polynomial (a constant denominator, nothing inverted), or
    /// `None`.
    pub(crate) fn polynomial(&self, ctx: &Ctx<'_>, e: Expr) -> Result<Option<Polynomial>, Error> {
        let Some(reading) = self.read(ctx, e)? else {
            return Ok(None);
        };
        let Some(denominator) = reading.denominator.constant_value() else {
            return Ok(None);
        };
        if !reading.nonzero.is_empty() || denominator.is_zero() {
            return Ok(None);
        }
        if self.cancels_atom(ctx, e, &reading.numerator)? {
            return Ok(None);
        }
        if denominator == Gaussian::ONE {
            return Ok(Some(reading.numerator));
        }
        Ok(Some(
            reading
                .numerator
                .scale(&denominator.reciprocal(ctx.run())?, ctx)?,
        ))
    }
}

/// Only the translation of kernel handles is trusted. The lowered tree has
/// the same meaning for partial atoms as the exact closed evaluator's tree.
struct Tree<'a, 'w> {
    ctx: &'a Ctx<'w>,
    atoms: TreeAtoms<'a>,
    literals: Vec<Rational>,
    remaining: usize,
}

/// An unguarded equality can number atoms as it lowers the values. When
/// lowering guards, use only atoms already present in the two values.
enum TreeAtoms<'a> {
    Known(&'a Atoms),
    Discover(AtomTable),
}

impl TreeAtoms<'_> {
    fn atom(&mut self, e: Expr) -> Option<Kind> {
        match self {
            Self::Known(atoms) => atoms.index_of(e).map(Kind::Atom),
            Self::Discover(atoms) => Some(Kind::Atom(atoms.intern(e))),
        }
    }

    fn len(&self) -> usize {
        match self {
            Self::Known(atoms) => atoms.list.len(),
            Self::Discover(atoms) => atoms.len(),
        }
    }
}

impl Tree<'_, '_> {
    fn literal(&mut self, value: Rational) -> Kind {
        let kind = Kind::Literal(self.literals.len());
        self.literals.push(value);
        kind
    }

    fn lower(&mut self, e: Expr, depth: usize) -> Result<Option<Kind>, Error> {
        if depth == 0 || self.remaining == 0 {
            return Ok(None);
        }
        self.remaining -= 1;
        self.ctx.check()?;
        Ok(match self.ctx.view(e)? {
            NodeView::Integer(n) => Some(self.literal(Rational::from_integer(n.clone()))),
            NodeView::Rational(q) => Some(self.literal(q.clone())),
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Add.id()
                || function == BuiltinFunction::Multiply.id() =>
            {
                self.associative(arguments, function == BuiltinFunction::Add.id(), depth - 1)?
            }
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Power.id() => {
                if integer_exponent(self.ctx, arguments)?.is_some() {
                    let Some(base) = self.lower(arguments[0], depth - 1)? else {
                        return Ok(None);
                    };
                    let Some(exponent) = self.lower(arguments[1], depth - 1)? else {
                        return Ok(None);
                    };
                    Some(binary(Op::Power(None), base, exponent))
                } else if is_imaginary_unit(self.ctx, arguments)? {
                    let Some(base) = self.lower(arguments[0], depth - 1)? else {
                        return Ok(None);
                    };
                    let Some(exponent) = self.lower(arguments[1], depth - 1)? else {
                        return Ok(None);
                    };
                    Some(binary(Op::Power(Some(Rational::ONE)), base, exponent))
                } else if matches!(&self.atoms, TreeAtoms::Known(atoms) if atoms.reciprocal_powers)
                    && let Some(positive) = reciprocal_base(self.ctx, arguments)?
                {
                    let Some(base) = self.lower(positive, depth - 1)? else {
                        return Ok(None);
                    };
                    let exponent = self.literal(Rational::ONE.negate());
                    Some(binary(Op::Power(None), base, exponent))
                } else {
                    self.atoms.atom(e)
                }
            }
            _ => self.atoms.atom(e),
        })
    }

    fn associative(
        &mut self,
        args: &[Expr],
        sum: bool,
        depth: usize,
    ) -> Result<Option<Kind>, Error> {
        match args {
            [] => Ok(Some(self.literal(if sum {
                Rational::ZERO
            } else {
                Rational::ONE
            }))),
            [arg] => self.lower(*arg, depth),
            _ => {
                // Balance a variadic node: the proof and stack depth do not
                // depend linearly on the number of terms in a flat sum.
                let (left, right) = args.split_at(args.len() / 2);
                let Some(a) = self.associative(left, sum, depth)? else {
                    return Ok(None);
                };
                let Some(b) = self.associative(right, sum, depth)? else {
                    return Ok(None);
                };
                Ok(Some(binary(if sum { Op::Add } else { Op::Multiply }, a, b)))
            }
        }
    }
}

fn reciprocal_base(ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<Option<Expr>, Error> {
    let [base, exponent] = arguments else {
        return Ok(None);
    };
    match ctx.view(*exponent)? {
        NodeView::Rational(q) if q.signum() < 0 => {
            ctx.power(*base, ctx.rational(q.negate())?).map(Some)
        }
        _ => Ok(None),
    }
}

fn binary(op: Op, a: Kind, b: Kind) -> Kind {
    Kind::Binary(op, Box::new(a), Box::new(b))
}

fn flatten(fraction: Fraction<Polynomial>) -> Reading {
    let mut pending = vec![fraction.restrictions];
    let mut nonzero = Vec::new();
    while let Some(next) = pending.pop() {
        match next {
            Restrictions::Empty => {}
            Restrictions::Both(a, b) => {
                pending.push(*b);
                pending.push(*a);
            }
            Restrictions::Nonzero(p, rest) => {
                nonzero.push(p);
                pending.push(*rest);
            }
        }
    }
    Reading {
        numerator: fraction.numerator,
        denominator: fraction.denominator,
        nonzero,
    }
}

pub(super) fn is_arithmetic(function: verin_kernel::FunctionId) -> bool {
    function == BuiltinFunction::Add.id()
        || function == BuiltinFunction::Multiply.id()
        || function == BuiltinFunction::Power.id()
}

/// Whether the power's arguments are `(-1, 1/2)`: the imaginary unit.
pub(super) fn is_imaginary_unit(ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<bool, Error> {
    let [base, exponent] = arguments else {
        return Ok(false);
    };
    let minus_one = matches!(ctx.view(*base)?, NodeView::Integer(n) if n.to_i64() == Some(-1));
    Ok(minus_one
        && matches!(ctx.view(*exponent)?, NodeView::Rational(q)
            if q.numerator().to_i64() == Some(1) && q.denominator().to_i64() == Some(2)))
}

pub(super) fn integer_exponent(ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<Option<i64>, Error> {
    let [_, exponent] = arguments else {
        return Ok(None);
    };
    Ok(match ctx.view(*exponent)? {
        NodeView::Integer(value) => value
            .to_i64()
            .filter(|n| n.unsigned_abs() <= MAXIMUM_EXPONENT),
        _ => None,
    })
}

/// Whether `target` occurs in `e` (in arguments, heads, guards, or bodies).
pub(crate) fn mentions(ctx: &Ctx<'_>, e: Expr, target: Expr) -> Result<bool, Error> {
    let mut seen = IdSet::default();
    let mut pending = vec![e];
    while let Some(e) = pending.pop() {
        if e == target {
            return Ok(true);
        }
        if !seen.insert(e) {
            continue;
        }
        match ctx.view(e)? {
            NodeView::Call { arguments, .. } => pending.extend_from_slice(arguments),
            NodeView::Apply { head, arguments } => {
                pending.push(head);
                pending.extend_from_slice(arguments);
            }
            NodeView::Guarded { value, conditions } => {
                pending.push(value);
                pending.extend_from_slice(conditions);
            }
            NodeView::Lambda { body, .. } => pending.push(body),
            _ => {}
        }
    }
    Ok(false)
}

/// The same canonical guard on both sides restricts both partial functions
/// equally. Only erase guards by handle equality, never by evaluation.
fn lower_subject(
    tree: &mut Tree<'_, '_>,
    expr: Expr,
    own: &[Expr],
    other: &[Expr],
) -> Result<Option<crate::core::claim::Subject>, Error> {
    use crate::core::claim::Subject;
    let Some(value) = tree.lower(expr, 128)? else {
        return Ok(None);
    };
    let mut side = Subject::Value(value);
    if own.len() > 128 {
        return Ok(None);
    }
    for &guard in own {
        if other.contains(&guard) {
            continue;
        }
        let Some((a, b)) = super::not_equal(tree.ctx, guard)? else {
            return Ok(None);
        };
        let (Some(l), Some(r)) = (tree.lower(a, 128)?, tree.lower(b, 128)?) else {
            return Ok(None);
        };
        side = Subject::UnlessEqual(Box::new(side), l, r);
    }
    Ok(Some(side))
}

pub(super) fn prove_identity(ctx: &Ctx<'_>, input: Expr, result: Expr) -> Result<bool, Error> {
    use crate::core::claim::Subject;
    use crate::core::claim_runtime::proves;
    use verin_arithmetic::ArithmeticError;
    let answer = if input == result {
        // The exact same handle can be represented by a single partial atom,
        // including trees too large to traverse or outside the scalar fragment.
        let x = Subject::Value(Kind::Atom(0));
        crate::core::claim::proves(1, &x, &x, &[], ctx.run())
    } else {
        let (l, lg) = super::split(ctx, input)?;
        let (r, rg) = super::split(ctx, result)?;
        if !crate::scalars::finite_symbols(ctx, &[input, result])? {
            return Ok(false);
        }
        // Every unshared guard atom must occur in a value. Missing indices
        // decline lowering; the core checks coverage in both directions.
        // When the guards are identical, lowering ignores them and there
        // is no need for a separate traversal to discover the atoms.
        let known;
        let atoms = if lg == rg {
            TreeAtoms::Discover(AtomTable::default())
        } else {
            known = Atoms::of(ctx, &[l, r])?;
            TreeAtoms::Known(&known)
        };
        let mut tree = Tree {
            ctx,
            atoms,
            literals: Vec::new(),
            remaining: 16384,
        };
        let (Some(a), Some(b)) = (
            lower_subject(&mut tree, l, &lg, &rg)?,
            lower_subject(&mut tree, r, &rg, &lg)?,
        ) else {
            return Ok(false);
        };
        // Guard-only coverage is useful for Laurent identities in scalar
        // variables. For opaque atoms, leave that broader search to a
        // checker that knows their relations (e.g. the wave coordinates).
        // Otherwise a cheap decline here can become a full rational
        // expansion before the specialized checker is reached.
        let guard_atoms = match &tree.atoms {
            TreeAtoms::Known(known) => known.only_symbols(ctx)?,
            TreeAtoms::Discover(_) => false,
        };
        proves(
            tree.atoms.len(),
            &a,
            &b,
            &tree.literals,
            guard_atoms,
            ctx.run(),
        )
    };
    match answer {
        Ok(b) => Ok(b),
        Err(ArithmeticError::Interrupted(i)) => Err(i.into()),
        Err(_) => Ok(false),
    }
}
