//! Sums of expressions: what the `sum` operation would call.
//!
//! The summand is read into a tower of sums and products over the rational
//! functions of the index. An indefinite sum is then a question of
//! telescoping. An infinite one is tried by the theorem that fits: rational
//! summands have values by polygamma functions, a telescoper has a limit,
//! and a hypergeometric series may have one of the classical values.

use verin_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, NodeView};

use crate::difference_field::{Element, Telescoper, Tower};
use crate::field::{
    ConstantField, Field, FunctionField, ParameterField, integer_roots, is_work_limit,
};
use crate::infinite::convergence::{Convergence, of_ratio};
use crate::infinite::hypergeometric::{Condition, Theorem, closed_form, series_of};
use crate::infinite::leading_term::decide;
use crate::infinite::rational::{RationalSum, alternating_rational_sum, rational_sum};
use crate::infinite::telescoped::telescoped_sum;
use crate::reading::{Constant, Constants, Reader, Summand, parameters};
use crate::shift::shift_fraction;
use crate::validity::Validity;

/// The most terms added one by one before a formula starts.
const PREFIX: i64 = 1 << 10;

/// The largest magnitude of a first index.
const START: u64 = 1 << 40;

/// What must hold for the value to be the sum.
#[derive(Clone, Debug, PartialEq)]
pub enum Requirement {
    Nonzero(Expr),
    /// No integer from `from` on is a root of this polynomial in the index:
    /// the terms are defined.
    NoIntegerRoot {
        polynomial: Expr,
        from: i64,
    },
    Hypothesis(Condition<Expr>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Method {
    Telescoping,
    Polygamma,
    Theorem(Theorem),
}

/// Where the requirements hold, the value is defined, and it is the sum.
/// The sum can exist where they don't: a case that the formula does not
/// cover.
#[derive(Clone, Debug, PartialEq)]
pub struct Answer {
    pub value: Expr,
    pub requirements: Vec<Requirement>,
    pub method: Method,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Indefinite {
    /// `Σ_{j=from}^{n-1} f(j)` as an expression in `n`, for `n ≥ from`.
    Value(Answer),
    /// No polynomial in the sums and products of the summand, and in new
    /// products of this kind, is a telescoper: a theorem if `exhaustive`.
    NoTelescoper { exhaustive: bool },
    /// The term at this index is not defined.
    Undefined { index: i64 },
    /// The summand is not of a form that is read.
    Unsupported,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Infinite {
    /// `Σ_{j≥from} f(j)`, in the order of the index.
    Value(Answer),
    /// The partial sums have no finite limit.
    Divergent,
    Undefined {
        index: i64,
    },
    /// Nothing was decided about the value; whether the sum converges may
    /// be, where no parameter occurs.
    Undecided {
        converges: Option<bool>,
    },
    Unsupported,
}

/// `Σ_{j=from}^{n-1} f(j)` for the summand `f(n)`.
pub fn indefinite_sum(
    ctx: &Ctx<'_>,
    summand: Expr,
    n: Expr,
    from: i64,
) -> Result<Indefinite, Error> {
    let read = with_summand(ctx, summand, n, from, |reader, tower, summand| {
        let g = match tower.telescoper(&summand.element)? {
            Telescoper::Found(g) => g,
            Telescoper::Absent { exhaustive } => {
                return Ok(Indefinite::NoTelescoper { exhaustive });
            }
        };
        let start = reader.f.constant(&tower.initial_value(&g)?);
        let value = g.subtract(reader.f, &tower.rational(start))?;
        let mut valid = Validity::default();
        valid.add_element(tower, &value)?;
        Ok(
            match reader.element_expression(tower, &value, &summand.sums)? {
                Some(value) => Indefinite::Value(Answer {
                    value,
                    requirements: requirements(reader, summand, from, valid)?,
                    method: Method::Telescoping,
                }),
                None => Indefinite::Unsupported,
            },
        )
    })?;
    Ok(match read {
        Read::Done(answer) => answer,
        Read::Undefined(index) => Indefinite::Undefined { index },
        Read::Unsupported => Indefinite::Unsupported,
        Read::Nothing => Indefinite::NoTelescoper { exhaustive: false },
    })
}

/// `Σ_{j≥from} f(j)` for the summand `f(n)`.
pub fn infinite_sum(ctx: &Ctx<'_>, summand: Expr, n: Expr, from: i64) -> Result<Infinite, Error> {
    let read = with_summand(ctx, summand, n, from, |reader, tower, summand| {
        let mut valid = Validity::default();
        let level = tower.sums().len();
        let found = infinite_element(reader, tower, level, &summand.element, &mut valid)?;
        Ok(match found {
            Found::Value(value, method, hypotheses) => {
                let mut all = requirements(reader, summand, from, valid)?;
                for hypothesis in &hypotheses {
                    all.push(Requirement::Hypothesis(reader.condition(hypothesis)?));
                }
                Infinite::Value(Answer {
                    value,
                    requirements: all,
                    method,
                })
            }
            Found::Divergent => Infinite::Divergent,
            // At special parameters a leading coefficient can vanish, and a
            // sum that converges for the others diverges.
            Found::Undecided(converges) => Infinite::Undecided {
                converges: converges.filter(|_| !reader.f.constants.is_generic()),
            },
        })
    })?;
    Ok(match read {
        Read::Done(answer) => answer,
        Read::Undefined(index) => Infinite::Undefined { index },
        Read::Unsupported => Infinite::Unsupported,
        Read::Nothing => Infinite::Undecided { converges: None },
    })
}

enum Read<T> {
    Done(T),
    Undefined(i64),
    Unsupported,
    /// The methods end without an answer, which is no statement about one.
    Nothing,
}

/// Reads the summand into a new tower for `body`. That the work limit was
/// reached is an answer of its own, never an absence.
fn with_summand<'c, 'w, T>(
    ctx: &'c Ctx<'w>,
    summand: Expr,
    n: Expr,
    from: i64,
    body: impl for<'f> FnOnce(
        &Reader<'f, 'f, 'c, 'w>,
        &Tower<'f, Constants<'c, 'w>>,
        &Summand,
    ) -> Result<T, Error>,
) -> Result<Read<T>, Error> {
    match read_summand(ctx, summand, n, from, body) {
        Err(error) if is_work_limit(&error) => Ok(Read::Nothing),
        other => other,
    }
}

fn read_summand<'c, 'w, T>(
    ctx: &'c Ctx<'w>,
    summand: Expr,
    n: Expr,
    from: i64,
    body: impl for<'f> FnOnce(
        &Reader<'f, 'f, 'c, 'w>,
        &Tower<'f, Constants<'c, 'w>>,
        &Summand,
    ) -> Result<T, Error>,
) -> Result<Read<T>, Error> {
    if from.unsigned_abs() > START {
        return Ok(Read::Unsupported);
    }
    let summand = ctx.force_tree(summand)?;
    // A quotient that was simplified brings its conditions with it.
    let (summand, guards) = match ctx.view(summand)? {
        NodeView::Guarded { value, conditions } => {
            let mut nonzero = Vec::with_capacity(conditions.len());
            for &condition in conditions {
                let Some(&[left, right]) =
                    crate::build::arguments_of(ctx, condition, BuiltinFunction::NotEqual)?
                else {
                    return Ok(Read::Unsupported);
                };
                nonzero.push(crate::build::subtract(ctx, left, right)?);
            }
            (value, nonzero)
        }
        _ => (summand, Vec::new()),
    };
    let mut expressions = guards.clone();
    expressions.push(summand);
    let Some(found) = parameters(ctx, n, &expressions)? else {
        return Ok(Read::Unsupported);
    };
    let constants = ParameterField::new(ctx, found.expressions.len());
    let functions = FunctionField::new(&constants);
    let reader = Reader::new(&functions, n, &found);
    let mut tower = Tower::new(&functions, from);
    let Some(mut summand) = reader.summand(&mut tower, summand)? else {
        return Ok(Read::Unsupported);
    };
    for guard in guards {
        if !reader.keep_guard(guard, &mut summand.divisors)? {
            return Ok(Read::Unsupported);
        }
    }
    let mut undefined = summand.undefined;
    for divisor in &summand.divisors {
        let first = integer_roots(&constants, divisor)?
            .into_iter()
            .find(|root| *root >= from);
        undefined = match (undefined, first) {
            (Some(x), Some(y)) => Some(x.min(y)),
            (x, y) => x.or(y),
        };
    }
    if let Some(index) = undefined {
        return Ok(Read::Undefined(index));
    }
    let mut related = false;
    for &parameter in &found.expressions {
        related |= !matches!(ctx.view(parameter)?, NodeView::Symbol(_));
    }
    match body(&reader, &tower, &summand) {
        // The formula is for independent parameters. Those that are not
        // symbols can have a relation, such as √2, √3, and √6 or a and √a,
        // for which it divides by zero.
        Err(error) if related && matches!(error.kind, ErrorKind::Undefined { .. }) => {
            Ok(Read::Nothing)
        }
        other => Ok(Read::Done(other?)),
    }
}

fn is_zero(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(crate::build::rational_value(ctx, e)?.is_some_and(|value| value.signum() == 0))
}

/// Where the terms and the answer are defined.
fn requirements(
    reader: &Reader<'_, '_, '_, '_>,
    summand: &Summand,
    from: i64,
    answer: Validity,
) -> Result<Vec<Requirement>, Error> {
    let k = reader.f.constants;
    let mut valid = Validity::default();
    for divisor in summand.divisors.iter().chain(&summand.inner_divisors) {
        valid.add_written_divisor(k, divisor)?;
    }
    valid.include(k, &answer)?;
    let valid = valid.without_implied(k, from)?;
    let mut found = Vec::new();
    for polynomial in &valid.without_roots {
        found.push(Requirement::NoIntegerRoot {
            polynomial: reader.polynomial(polynomial)?,
            from,
        });
    }
    for polynomial in &valid.nonzero {
        let value = reader.parameter_polynomial(polynomial)?;
        if is_zero(reader.ctx(), value)? {
            return Err(Error::new(
                ErrorKind::Undefined { condition: None },
                "the parameters are numbers for which the formula divides by zero",
            ));
        }
        found.push(Requirement::Nonzero(value));
    }
    Ok(found)
}

enum Found {
    Value(Expr, Method, Vec<Condition<Constant>>),
    Divergent,
    Undecided(Option<bool>),
}

/// The sum over all indices of an element of the tower with the first
/// `level` sums. A sum is taken below its own level, so this ends.
fn infinite_element<'c, 'w>(
    reader: &Reader<'_, '_, 'c, 'w>,
    tower: &Tower<'_, Constants<'c, 'w>>,
    level: usize,
    e: &Element<Constant>,
    valid: &mut Validity,
) -> Result<Found, Error> {
    let f = reader.f;
    let k = f.constants;
    k.check()?;
    // One term without sums is a hypergeometric term.
    let single = {
        let mut terms = e.terms();
        match (terms.next(), terms.next()) {
            (Some((key, value)), None) if key.sums.is_empty() => Some((key, value)),
            (None, _) => {
                let zero = reader.constant(&k.zero())?;
                return Ok(Found::Value(zero, Method::Telescoping, Vec::new()));
            }
            _ => None,
        }
    };
    let Some((key, value)) = single else {
        let converges = decide(tower, e)?.converges();
        if converges == Some(false) {
            // As above, for parameters this is the generic answer only.
            return Ok(if k.is_generic() {
                Found::Undecided(None)
            } else {
                Found::Divergent
            });
        }
        return Ok(match telescoped(reader, tower, level, e, valid)? {
            Some(value) => Found::Value(value, Method::Telescoping, Vec::new()),
            None => Found::Undecided(converges),
        });
    };
    if key.products.is_empty() {
        let found = if key.sign {
            alternating_rational_sum(f, value, tower.from)?
        } else {
            rational_sum(f, value, tower.from)?
        };
        return Ok(match found {
            RationalSum::Value(sum) => match reader.polygamma_sum(&sum)? {
                Some(value) => {
                    valid.add_polygamma_sum(k, &sum)?;
                    Found::Value(value, Method::Polygamma, Vec::new())
                }
                None => Found::Undecided(Some(true)),
            },
            // A leading coefficient with parameters can vanish.
            RationalSum::Divergent if k.is_generic() => Found::Undecided(None),
            RationalSum::Divergent => Found::Divergent,
            RationalSum::Undefined { .. } => Found::Undecided(None),
        });
    }

    let ratio = f.multiply(
        &tower.quotient(key)?,
        &f.divide(&shift_fraction(f, value, 1)?, value)?,
    )?;
    let convergence = of_ratio(f, &ratio)?;
    let mut hypotheses = Vec::new();
    match &convergence {
        Convergence::Divergent(_) if !k.is_generic() => return Ok(Found::Divergent),
        Convergence::Divergent(_) | Convergence::Undecided => {
            // A theorem can still bring a condition on the argument.
        }
        Convergence::Where {
            negative_real_part, ..
        } => hypotheses.push(Condition::PositiveRealPart(k.negate(negative_real_part)?)),
        Convergence::Absolute(_) | Convergence::Conditional(_) => {}
    }
    if convergence.converges() == Some(true)
        && let Some(value) = telescoped(reader, tower, level, e, valid)?
    {
        return Ok(Found::Value(value, Method::Telescoping, hypotheses));
    }

    // Past the last zero of the term, the first value is not zero.
    let start = integer_roots(k, &value.numerator)?
        .last()
        .map_or(tower.from, |root| tower.from.max(root.saturating_add(1)));
    let undecided = Found::Undecided(convergence.converges());
    let Some(skipped) = start
        .checked_sub(tower.from)
        .filter(|skipped| *skipped <= PREFIX)
    else {
        return Ok(undecided);
    };
    let Some(series) = series_of(f, &ratio, start)? else {
        return Ok(undecided);
    };
    let Some(closed) = closed_form(k, &series)? else {
        return Ok(undecided);
    };
    // A series that ends at a symbolic index is not this sum: the factor
    // n + a of a term is (a+1)ₙ/(a)ₙ, which for a = -3 is zero at one index
    // and not from there on.
    if closed
        .conditions
        .iter()
        .any(|condition| matches!(condition, Condition::NonnegativeInteger(_)))
    {
        return Ok(undecided);
    }
    let values = tower.values(e, skipped as usize + 1)?;
    let Some((first, before)) = values.split_last() else {
        return Ok(undecided);
    };
    let mut prefix = k.zero();
    for value in before {
        prefix = k.add(&prefix, value)?;
    }
    let Some(series_value) = reader.series_value(&closed.value)? else {
        return Ok(undecided);
    };
    let ctx = reader.ctx();
    let value = crate::build::add(
        ctx,
        &[
            reader.constant(&prefix)?,
            crate::build::multiply(ctx, &[reader.constant(first)?, series_value])?,
        ],
    )?;
    valid.add_constant(k, &prefix)?;
    valid.add_constant(k, first)?;
    valid.add_series_value(k, &closed.value)?;
    for parameter in series.upper.iter().chain(&series.lower) {
        valid.add_constant(k, parameter)?;
    }
    hypotheses.retain(|hypothesis| !closed.conditions.contains(hypothesis));
    hypotheses.extend(closed.conditions);
    for condition in reader.poles_of_value(&closed.value)? {
        let implied = match &condition {
            Condition::NotNonpositiveInteger(a) => {
                hypotheses.contains(&Condition::PositiveRealPart(a.clone()))
            }
            _ => false,
        };
        if !implied && !hypotheses.contains(&condition) {
            hypotheses.push(condition);
        }
    }
    Ok(Found::Value(
        value,
        Method::Theorem(closed.theorem),
        hypotheses,
    ))
}

/// The limit of a telescoper, with the values of the sums in it that have
/// one without conditions.
fn telescoped<'c, 'w>(
    reader: &Reader<'_, '_, 'c, 'w>,
    tower: &Tower<'_, Constants<'c, 'w>>,
    level: usize,
    e: &Element<Constant>,
    valid: &mut Validity,
) -> Result<Option<Expr>, Error> {
    let Some(found) = telescoped_sum(tower, level, e)? else {
        return Ok(None);
    };
    let (limit, k) = (found.limit, reader.f.constants);
    // Only what belongs to an answer is kept.
    let mut own = Validity::default();
    own.add_limit(k, &found.telescoper)?;
    own.add_constant(k, &limit.constant)?;
    for coefficient in limit.terms.values() {
        own.add_constant(k, coefficient)?;
    }
    let needed = limit.terms.keys().map(Vec::len).max().unwrap_or(0);
    let mut sums = Vec::with_capacity(needed);
    for (index, difference) in tower.sums()[..needed].iter().enumerate() {
        // A sum that does not occur may diverge: it only keeps its place.
        let occurs = limit
            .terms
            .keys()
            .any(|exponents| exponents.get(index).is_some_and(|exponent| *exponent > 0));
        if !occurs {
            sums.push(crate::build::integer(reader.ctx(), 0)?);
            continue;
        }
        match infinite_element(reader, tower, index, difference, &mut own)? {
            Found::Value(value, _, hypotheses) if hypotheses.is_empty() => sums.push(value),
            _ => return Ok(None),
        }
    }
    let Some(value) = reader.limit_value(&limit, &sums)? else {
        return Ok(None);
    };
    let RationalSum::Value(rest) = rational_sum(reader.f, &found.rest, tower.from)? else {
        return Ok(None);
    };
    own.add_polygamma_sum(k, &rest)?;
    let Some(rest) = reader.polygamma_sum(&rest)? else {
        return Ok(None);
    };
    valid.include(k, &own)?;
    Ok(Some(crate::build::add(reader.ctx(), &[value, rest])?))
}
