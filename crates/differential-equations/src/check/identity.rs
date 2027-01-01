//! Whether an expression is zero, as an identity: everywhere it is
//! defined, or exactly where roots have certain signs.
//!
//! The expression is read as a fraction `N/D` of its [`Atoms`]. Each root
//! has its relation `t^q = b`, and `N` is reduced by them from the last
//! root to the first. A square root of a square depends on the other
//! atoms: `√(w²) = ±w`, with a sign that depends on the point. Then `N` is
//! tried for every choice of signs, and the ones where it vanishes give the
//! condition. That is where a solution such as `y = (x + C)²/4` of
//! `y' = √y` gets its condition `x + C ≥ 0`.
//!
//! An answer "zero" is a proof from these relations, and [`Statement`]
//! keeps what a checker needs to repeat it. Failure proves nothing.

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, Integer, Truth};
use verin_number_theory::{NumberTheoryError, integer_square_root};
use verin_polynomials::{Monomial, MultivariateIntegerPolynomial as Polynomial};

use super::atoms::{Atom, AtomReader, Atoms, power, undefined};
use super::waves;
use crate::build;
use crate::field::{Field, ParameterField, ParameterFraction};
use crate::reading::polynomial_expression;

/// The most square roots of squares whose signs are told apart.
const SIGNS: usize = 6;
/// The most independent square roots whose products are tried as the
/// square root of another.
const PRODUCTS: usize = 6;
/// Why a sign that holds wherever it is defined is enough here.
const ATOMS: &str = "the claim is made where every atom of the expression has a value";

#[derive(Clone, Debug)]
pub enum Vanishing {
    /// Zero where the conditions hold (none: wherever it is defined).
    Under {
        conditions: Vec<Expr>,
        statement: Box<Statement>,
    },
    /// Not proved.
    Unknown,
}

/// What proves that an expression is zero, for a certificate.
///
/// For all values of the `atoms` with `relations`, one of the
/// `alternatives` and nonzero `denominator`, `numerator = 0`: a polynomial
/// identity modulo the relations. In Lean, after `field_simp`, a
/// `linear_combination` of the relations; each relation is an instance of
/// one lemma (`Complex.cpow_nat_inv_pow` for a root), and the atoms are
/// replaced by what they stand for.
#[derive(Clone, Debug)]
pub struct Statement {
    /// The expression claimed to be zero.
    pub claim: Expr,
    /// What each indeterminate stands for.
    pub atoms: Vec<Expr>,
    /// Equations `tᵢ^q = bᵢ`, with the powers written out.
    pub relations: Vec<Expr>,
    /// Equations `tⱼ = ±wⱼ`, one list for each way the identity holds;
    /// empty when it holds without.
    pub alternatives: Vec<Vec<Expr>>,
    pub numerator: Expr,
    pub denominator: Expr,
}

/// A square root that is `±value` of other atoms.
struct Dependent {
    atom: usize,
    value: ParameterFraction,
    /// A sign known from the facts.
    sign: Option<bool>,
}

/// The atoms with what is known about their roots.
pub(crate) struct Relations<'a, 'c, 'w> {
    pub(crate) k: &'a ParameterField<'c, 'w>,
    pub(crate) atoms: &'a Atoms,
    /// The reduced base of each root, by atom.
    bases: Vec<Option<ParameterFraction>>,
    /// Conditions that hold at every point of interest.
    assumed: &'a [Expr],
}

impl<'a, 'c, 'w> Relations<'a, 'c, 'w> {
    pub(crate) fn new(reader: &AtomReader<'a, 'c, 'w>, assumed: &'a [Expr]) -> Result<Self, Error> {
        let mut relations = Relations {
            k: reader.k,
            atoms: reader.atoms,
            bases: vec![None; reader.atoms.atoms.len()],
            assumed,
        };
        for (position, atom) in reader.atoms.atoms.iter().enumerate() {
            if let Atom::Root { base, .. } = atom {
                // The base only has atoms before this one.
                let base = relations.reduce(&reader.read(*base)?)?;
                relations.bases[position] = Some(base);
            }
        }
        Ok(relations)
    }

    /// An equal fraction whose numerator has every root below its index.
    /// Fails with `Undefined` when the denominator is zero.
    pub(crate) fn reduce(&self, a: &ParameterFraction) -> Result<ParameterFraction, Error> {
        let mut value = a.clone();
        for position in (0..self.atoms.atoms.len()).rev() {
            let (Atom::Root { index, .. }, Some(base)) =
                (&self.atoms.atoms[position], &self.bases[position])
            else {
                continue;
            };
            let above = self.lower(&value.numerator, position, *index, base)?;
            let below = self.lower(&value.denominator, position, *index, base)?;
            if self.k.is_zero(&below) {
                return Err(undefined());
            }
            value = self.k.divide(&above, &below)?;
        }
        Ok(value)
    }

    /// `p` with `t^(q a + r)` replaced by `base^a t^r`.
    fn lower(
        &self,
        p: &Polynomial,
        position: usize,
        index: i64,
        base: &ParameterFraction,
    ) -> Result<ParameterFraction, Error> {
        let k = self.k;
        let index = index as u32;
        let mut layers: Vec<(u32, Vec<(Monomial, Integer)>)> = Vec::new();
        for (monomial, coefficient) in p.terms() {
            let exponent = monomial.exponents()[position];
            let layer = exponent / index;
            let entry = (
                monomial.with_exponent(position, exponent % index),
                coefficient.clone(),
            );
            match layers.iter_mut().find(|(known, _)| *known == layer) {
                Some((_, terms)) => terms.push(entry),
                None => layers.push((layer, vec![entry])),
            }
        }
        let mut sum = k.zero();
        for (layer, terms) in layers {
            let part = self.whole(
                Polynomial::new(k.count, p.order(), terms).map_err(crate::polynomial_error)?,
            )?;
            let scale = power(k, base, i64::from(layer))?;
            sum = k.add(&sum, &k.multiply(&part, &scale)?)?;
        }
        Ok(sum)
    }

    fn whole(&self, p: Polynomial) -> Result<ParameterFraction, Error> {
        let one = self.k.one().denominator;
        self.k.polynomial_fraction(p, one)
    }

    /// A `w` with `w² = a` as rational functions of the atoms, `ⅈ` allowed.
    fn square_root(
        &self,
        reader: &AtomReader<'_, '_, '_>,
        a: &ParameterFraction,
    ) -> Result<Option<ParameterFraction>, Error> {
        let k = self.k;
        let run = k.ctx.run();
        if k.is_zero(a) {
            return Ok(Some(k.zero()));
        }
        let product = a
            .numerator
            .multiply(&a.denominator, run)
            .map_err(crate::polynomial_error)?;
        let factorization = product.factor(run).map_err(crate::polynomial_error)?;
        if factorization.factors.iter().any(|(_, n)| n % 2 == 1) {
            return Ok(None);
        }
        let (content, exact) = integer_square_root(&factorization.content.abs(), run).map_err(
            |error| match error {
                NumberTheoryError::Interrupted(interrupt) => interrupt.into(),
                other => crate::internal(&other.to_string()),
            },
        )?;
        if !exact {
            return Ok(None);
        }
        let mut root = Polynomial::constant(k.count, product.order(), content);
        for (factor, n) in &factorization.factors {
            let half = factor
                .power(*n as u64 / 2, run)
                .map_err(crate::polynomial_error)?;
            root = root.multiply(&half, run).map_err(crate::polynomial_error)?;
        }
        let mut value = k.divide(&self.whole(root)?, &self.whole(a.denominator.clone())?)?;
        if factorization.content.is_negative() {
            value = k.multiply(&value, &reader.imaginary_unit()?)?;
        }
        self.reduce(&value).map(Some)
    }

    /// The square roots that are, up to sign, rational functions of the
    /// atoms before them.
    fn dependent(&self, reader: &AtomReader<'_, '_, '_>) -> Result<Vec<Dependent>, Error> {
        let k = self.k;
        let mut independent: Vec<usize> = Vec::new();
        let mut found = Vec::new();
        for (position, atom) in self.atoms.atoms.iter().enumerate().skip(1) {
            let (Atom::Root { index: 2, .. }, Some(base)) = (atom, &self.bases[position]) else {
                continue;
            };
            let tried = independent.len().min(PRODUCTS);
            let mut value = None;
            for subset in 0u32..1 << tried {
                k.check()?;
                let (mut square, mut roots) = (base.clone(), k.one());
                for (bit, other) in independent.iter().take(tried).enumerate() {
                    if subset & (1 << bit) != 0
                        && let Some(other_base) = &self.bases[*other]
                    {
                        square = k.multiply(&square, other_base)?;
                        roots = k.multiply(&roots, &k.parameter(*other)?)?;
                    }
                }
                if let Some(w) = self.square_root(reader, &self.reduce(&square)?)? {
                    value = Some(self.reduce(&k.divide(&w, &roots)?)?);
                    break;
                }
            }
            match value {
                Some(value) => {
                    let sign = self.known_sign(&value)?;
                    found.push(Dependent {
                        atom: position,
                        value,
                        sign,
                    });
                }
                None => independent.push(position),
            }
        }
        Ok(found)
    }

    pub(crate) fn expression(&self, a: &ParameterFraction) -> Result<Expr, Error> {
        let ctx = self.k.ctx;
        if let Some(value) = waves::expression(self, a)? {
            return Ok(value);
        }
        let atoms = (0..self.atoms.atoms.len())
            .map(|position| self.atoms.expression(ctx, position))
            .collect::<Result<Vec<_>, _>>()?;
        let above = polynomial_expression(ctx, &atoms, &a.numerator)?;
        let below = polynomial_expression(ctx, &atoms, &a.denominator)?;
        build::divide(ctx, above, below)
    }

    /// Whether `e ≥ 0` by its facts or the assumed conditions, which also
    /// make the principal root of an assumed `b ≥ 0` not negative.
    fn is_nonnegative(&self, e: Expr) -> Result<bool, Error> {
        let ctx = self.k.ctx;
        if let Some(&[base, exponent]) = build::arguments_of(ctx, e, F::Power)?
            && build::rational_value(ctx, exponent)?.is_some()
            && self.is_nonnegative(base)?
        {
            return Ok(true);
        }
        if !build::is_real(ctx, e)? {
            return Ok(false);
        }
        let bound = build::nonnegative(ctx, e)?;
        // `e` consists of atoms of the expression that is claimed to vanish.
        let holds = build::decide(ctx, bound)?.where_defined(ATOMS) == Truth::True;
        if holds || self.assumed.contains(&bound) {
            return Ok(true);
        }
        let strict = ctx.construct_builtin(F::Greater, &[e, build::integer(ctx, 0)?])?;
        Ok(self.assumed.contains(&strict))
    }

    /// The sign of `value` from those of its factors: `Some(true)` for
    /// `value ≥ 0`, `Some(false)` for `value ≤ 0`.
    fn sign_of_factors(&self, value: &ParameterFraction) -> Result<Option<bool>, Error> {
        let ctx = self.k.ctx;
        let atoms = (0..self.atoms.atoms.len())
            .map(|position| self.atoms.expression(ctx, position))
            .collect::<Result<Vec<_>, _>>()?;
        let mut positive = true;
        for p in [&value.numerator, &value.denominator] {
            if p.is_zero() {
                return Ok(None);
            }
            let factorization = p.factor(ctx.run()).map_err(crate::polynomial_error)?;
            if factorization.content.is_negative() {
                positive = !positive;
            }
            for (factor, multiplicity) in &factorization.factors {
                let e = polynomial_expression(ctx, &atoms, factor)?;
                if self.is_nonnegative(e)? {
                    continue;
                }
                if multiplicity % 2 == 0 {
                    if build::is_real(ctx, e)? {
                        continue;
                    }
                    return Ok(None);
                }
                if !self.is_nonnegative(build::negate(ctx, e)?)? {
                    return Ok(None);
                }
                positive = !positive;
            }
        }
        Ok(Some(positive))
    }

    /// `Some(true)` when `value ≥ 0` is known, so that it is the principal
    /// root of its square; `Some(false)` when `-value ≥ 0` is.
    ///
    /// Without the assumed conditions, the lower half of the circle would
    /// pass for a solution that only the upper half is, under a condition
    /// such as `√(1/(1 - x²)) = -1/√(1 - x²)` that no real point satisfies.
    fn known_sign(&self, value: &ParameterFraction) -> Result<Option<bool>, Error> {
        let ctx = self.k.ctx;
        if let Some(sign) = self.sign_of_factors(value)? {
            return Ok(Some(sign));
        }
        for (sign, value) in [(true, value.clone()), (false, self.k.negate(value)?)] {
            let e = match self.expression(&value) {
                Ok(e) => e,
                Err(error) if crate::is_undefined(&error) => return Ok(None),
                Err(error) => return Err(error),
            };
            if build::is_real(ctx, e)?
                && build::decide(ctx, build::nonnegative(ctx, e)?)?.where_defined(ATOMS)
                    == Truth::True
            {
                return Ok(Some(sign));
            }
        }
        Ok(None)
    }

    /// `root = ±value` as a condition: for a real value, that it is not
    /// negative.
    fn sign_condition(&self, dependent: &Dependent, sign: bool) -> Result<Expr, Error> {
        let ctx = self.k.ctx;
        let value = if sign {
            dependent.value.clone()
        } else {
            self.k.negate(&dependent.value)?
        };
        let value = self.expression(&value)?;
        if build::is_real(ctx, value)? {
            return build::nonnegative(ctx, value);
        }
        build::equal(ctx, self.atoms.expression(ctx, dependent.atom)?, value)
    }

    /// `p` with the dependent roots replaced by `±value`.
    fn with_signs(
        &self,
        p: &Polynomial,
        dependent: &[Dependent],
        signs: &[bool],
    ) -> Result<ParameterFraction, Error> {
        let k = self.k;
        let mut value = self.whole(p.clone())?;
        for (root, sign) in dependent.iter().zip(signs).rev() {
            let by = if *sign {
                root.value.clone()
            } else {
                k.negate(&root.value)?
            };
            // An index of one replaces every power.
            let above = self.lower(&value.numerator, root.atom, 1, &by)?;
            let below = self.lower(&value.denominator, root.atom, 1, &by)?;
            if k.is_zero(&below) {
                return Err(undefined());
            }
            value = self.reduce(&k.divide(&above, &below)?)?;
        }
        Ok(value)
    }
}

/// Whether `e` is zero, and where.
pub fn vanishing(ctx: &Ctx<'_>, e: Expr) -> Result<Vanishing, Error> {
    vanishing_where(ctx, e, &[])
}

/// Whether `e` is zero, and where, at points that satisfy `assumed`.
pub fn vanishing_where(ctx: &Ctx<'_>, e: Expr, assumed: &[Expr]) -> Result<Vanishing, Error> {
    let mut atoms = Atoms::assuming(ctx, assumed)?;
    atoms.collect(ctx, e)?;
    let k = ParameterField::new(ctx, atoms.atoms.len()).with_share(4);
    let reader = AtomReader {
        k: &k,
        atoms: &atoms,
    };
    let value = reader.read(e)?;
    let relations = Relations::new(&reader, assumed)?;
    let reduced = relations.reduce(&value)?;

    let mut conditions = atoms.conditions.clone();
    let mut alternatives = Vec::new();
    if !k.is_zero(&reduced) {
        let dependent = relations.dependent(&reader)?;
        let Some(found) = sign_patterns(&relations, &reduced.numerator, &dependent)? else {
            return Ok(Vanishing::Unknown);
        };
        let mut choices = Vec::new();
        for pattern in &found {
            let mut equations = Vec::new();
            let mut signs = Vec::new();
            for (root, sign) in dependent.iter().zip(pattern) {
                let Some(sign) = sign else { continue };
                let value = if *sign {
                    root.value.clone()
                } else {
                    k.negate(&root.value)?
                };
                equations.push(build::equal(
                    ctx,
                    atoms.expression(ctx, root.atom)?,
                    relations.expression(&value)?,
                )?);
                if root.sign.is_none() {
                    let condition = relations.sign_condition(root, *sign)?;
                    build::add_condition(ctx, &mut signs, condition)?;
                }
            }
            alternatives.push(equations);
            choices.push(signs);
        }
        // One alternative without a condition makes the others superfluous.
        if !choices.iter().any(Vec::is_empty) {
            match choices.as_slice() {
                [only] => {
                    for condition in only {
                        build::add_condition(ctx, &mut conditions, *condition)?;
                    }
                }
                _ => {
                    let parts = choices
                        .iter()
                        .map(|choice| build::conjunction(ctx, choice))
                        .collect::<Result<Vec<_>, _>>()?;
                    let any = ctx.construct_builtin(F::Or, &parts)?;
                    build::add_condition(ctx, &mut conditions, any)?;
                }
            }
        }
    }
    let statement = statement(&relations, e, &value, alternatives)?;
    Ok(Vanishing::Under {
        conditions,
        statement: Box::new(statement),
    })
}

/// A sign for each dependent root, or `None` where it does not matter.
type Pattern = Vec<Option<bool>>;

/// The signs of the dependent roots for which `p` is zero, or `None` when
/// there are none.
fn sign_patterns(
    relations: &Relations<'_, '_, '_>,
    p: &Polynomial,
    dependent: &[Dependent],
) -> Result<Option<Vec<Pattern>>, Error> {
    if dependent.is_empty() || dependent.len() > SIGNS {
        return Ok(None);
    }
    let mut zero: Vec<Vec<bool>> = Vec::new();
    for choice in 0u32..1 << dependent.len() {
        let signs: Vec<bool> = (0..dependent.len())
            .map(|bit| choice & (1 << bit) == 0)
            .collect();
        if dependent
            .iter()
            .zip(&signs)
            .any(|(root, sign)| root.sign.is_some_and(|known| known != *sign))
        {
            continue;
        }
        relations.k.check()?;
        match relations.with_signs(p, dependent, &signs) {
            Ok(value) if relations.k.is_zero(&value) => zero.push(signs),
            Ok(_) => {}
            // No point has these signs.
            Err(error) if crate::is_undefined(&error) => {}
            Err(error) => return Err(error),
        }
    }
    if zero.is_empty() {
        return Ok(None);
    }
    // A root matters when flipping its sign can leave the set.
    let matters: Vec<bool> = dependent
        .iter()
        .enumerate()
        .map(|(position, root)| {
            root.sign.is_some()
                || zero.iter().any(|signs| {
                    let mut flipped = signs.clone();
                    flipped[position] = !flipped[position];
                    !zero.contains(&flipped)
                })
        })
        .collect();
    let mut patterns: Vec<Pattern> = Vec::new();
    for signs in zero {
        let pattern: Pattern = signs
            .iter()
            .zip(&matters)
            .map(|(sign, matters)| matters.then_some(*sign))
            .collect();
        if !patterns.contains(&pattern) {
            patterns.push(pattern);
        }
    }
    Ok(Some(patterns))
}

fn statement(
    relations: &Relations<'_, '_, '_>,
    claim: Expr,
    value: &ParameterFraction,
    alternatives: Vec<Vec<Expr>>,
) -> Result<Statement, Error> {
    let ctx = relations.k.ctx;
    let atoms = (0..relations.atoms.atoms.len())
        .map(|position| relations.atoms.expression(ctx, position))
        .collect::<Result<Vec<_>, _>>()?;
    // Held, so that the powers of roots do not evaluate.
    let held = atoms
        .iter()
        .map(|atom| ctx.construct_builtin(F::Hold, &[*atom]))
        .collect::<Result<Vec<_>, _>>()?;
    let mut equations = Vec::new();
    for (position, atom) in relations.atoms.atoms.iter().enumerate() {
        if let Atom::Root { base, index } = atom {
            let power = build::power(ctx, held[position], *index)?;
            equations.push(build::equal(ctx, power, *base)?);
        }
    }
    Ok(Statement {
        claim,
        numerator: polynomial_expression(ctx, &held, &value.numerator)?,
        denominator: polynomial_expression(ctx, &held, &value.denominator)?,
        atoms,
        relations: equations,
        alternatives,
    })
}
