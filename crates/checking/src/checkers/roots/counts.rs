//! The `root_counts` checker: the whole claim of `all_roots`, `real_roots`,
//! and `root_of`, by exact counts around guaranteed boxes.
//!
//! With `p = c Π q^m` the square-free decomposition and `s = Π q`, each
//! value gets a box that holds exactly one root of `s`. The one `q` with a
//! root there gives its multiplicity. Two boxes stand for one root when a
//! box around both still holds one, and for different roots when they are
//! in strict root order. For a list, each root must be repeated as often as
//! its multiplicity, and the length must be the number of roots: the degree,
//! or Sturm's count of the real ones. For an index, the roots before the
//! value are counted. All counts are exact, so a wrong one refutes the
//! result. A question that the boxes leave open makes the whole claim
//! `Inconclusive`.

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;
use verin_kernel::{Ctx, Error, EvidenceLevel, Expr, IdMap, Value};
use verin_polynomials::{ComplexBox as RationalBox, IntegerPolynomial, PolynomialError};

use super::super::evaluate::{Evaluation, Evaluator};
use super::reading::{lower, read_polynomial, upper};
use super::{internal, refuted, ties};

/// The precisions of the boxes, tried in order.
const PRECISIONS: [u64; 4] = [32, 64, 128, 256];

/// The input polynomial, taken apart.
struct Problem {
    degree: usize,
    square_free: IntegerPolynomial,
    /// Coprime square-free factors with their multiplicities.
    factors: Vec<(IntegerPolynomial, usize)>,
}

/// An open box with exactly one root of the square-free part.
struct Place {
    area: RationalBox,
    /// Whether the root is real; the box is then a real interval. The box
    /// of any other root does not meet the real axis.
    real: bool,
    /// The precision's index in [`PRECISIONS`].
    level: usize,
}

enum Relation {
    Same,
    Before,
    After,
}

pub(super) fn check_all_roots(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    check_list(ctx, inputs, output, false)
}

pub(super) fn check_real_roots(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    check_list(ctx, inputs, output, true)
}

fn check_list(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
    real_only: bool,
) -> Result<EvidenceLevel, Error> {
    let ([Value::Expr(polynomial), Value::Expr(variable), ..], Value::List(items)) =
        (inputs, output)
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    // Each value with the number of times it is repeated in a row.
    let mut groups: Vec<(Expr, usize)> = Vec::new();
    for item in items {
        let &Value::Expr(value) = item else {
            return Ok(EvidenceLevel::Unsupported);
        };
        match groups.last_mut() {
            Some((last, times)) if *last == value => *times += 1,
            _ => groups.push((value, 1)),
        }
    }
    let Some(problem) = Problem::read(ctx, *polynomial, *variable)? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let expected = if real_only {
        problem.real_roots_below(None, ctx.run())?
    } else {
        Some(problem.degree)
    };
    let Some(expected) = expected else {
        return Ok(EvidenceLevel::Inconclusive);
    };
    if items.len() != expected {
        return Err(refuted(*polynomial, "the number of roots is wrong"));
    }
    // The root of the last groups, and how often they repeat it.
    let mut current: Option<(Expr, Place, usize)> = None;
    for (value, times) in groups {
        let Some(mut place) = problem.locate(ctx, value, 0)? else {
            return Ok(EvidenceLevel::Inconclusive);
        };
        if real_only && !place.real {
            return Err(refuted(value, "a root is not real"));
        }
        let mut repeated = times;
        if let Some((last, mut last_place, last_times)) = current.take() {
            let relation = problem.relation(ctx, last, &mut last_place, value, &mut place)?;
            match relation {
                None => return Ok(EvidenceLevel::Inconclusive),
                Some(Relation::After) => {
                    return Err(refuted(value, "the roots are not in root order"));
                }
                Some(Relation::Same) => repeated += last_times,
                Some(Relation::Before) => {
                    if !problem.repeats(ctx, last, &last_place, last_times)? {
                        return Ok(EvidenceLevel::Inconclusive);
                    }
                }
            }
        }
        current = Some((value, place, repeated));
    }
    if let Some((value, place, times)) = current
        && !problem.repeats(ctx, value, &place, times)?
    {
        return Ok(EvidenceLevel::Inconclusive);
    }
    Ok(EvidenceLevel::NumericallyChecked)
}

pub(super) fn check_root_of(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let (
        [
            Value::Expr(polynomial),
            Value::Expr(variable),
            Value::Integer(index),
        ],
        &Value::Expr(value),
    ) = (inputs, output)
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let Some(problem) = Problem::read(ctx, *polynomial, *variable)? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let index = index.to_i64().and_then(|index| usize::try_from(index).ok());
    let Some(index) = index.filter(|&index| index < problem.degree) else {
        return Err(refuted(value, "there is no root of this index"));
    };
    let mut level = 0;
    while let Some(place) = problem.locate(ctx, value, level)? {
        if let Some(multiplicity) = problem.multiplicity(&place, ctx.run())?
            && let Some(before) = problem.roots_before(&place, multiplicity, ctx.run())?
        {
            return if (before..before + multiplicity).contains(&index) {
                Ok(EvidenceLevel::NumericallyChecked)
            } else {
                Err(refuted(value, "the root has another index"))
            };
        }
        level = place.level + 1;
    }
    Ok(EvidenceLevel::Inconclusive)
}

impl Problem {
    fn read(ctx: &Ctx<'_>, polynomial: Expr, variable: Expr) -> Result<Option<Problem>, Error> {
        let run = ctx.run();
        let Some(read) = read_polynomial(ctx, polynomial, variable)? else {
            return Ok(None);
        };
        let Some(degree) = read.degree() else {
            return Ok(None);
        };
        let factors = match read.square_free_decomposition(run) {
            Ok((_, factors)) => factors,
            Err(PolynomialError::Interrupted(interrupt)) => return Err(interrupt.into()),
            Err(_) => return Ok(None),
        };
        let mut square_free = IntegerPolynomial::constant(Integer::ONE);
        let mut total = 0;
        for (factor, multiplicity) in &factors {
            square_free = square_free.multiply(factor, run)?;
            total += factor.degree().unwrap_or(0) * multiplicity;
        }
        Ok((total == degree).then_some(Problem {
            degree,
            square_free,
            factors,
        }))
    }

    /// The real roots below `end` (all without one), with multiplicity.
    fn real_roots_below(&self, end: Option<&Rational>, run: &Run) -> Result<Option<usize>, Error> {
        let mut total = 0;
        for (factor, multiplicity) in &self.factors {
            let Some(count) = decided(factor.real_root_count(None, end, run))? else {
                return Ok(None);
            };
            total += count * multiplicity;
        }
        Ok(Some(total))
    }

    /// A box of `value` with one root, from the precision `level` on;
    /// `None` when none of them decides. A box without a root refutes it.
    fn locate(&self, ctx: &Ctx<'_>, value: Expr, level: usize) -> Result<Option<Place>, Error> {
        let run = ctx.run();
        let point = IdMap::default();
        for (level, &precision) in PRECISIONS.iter().enumerate().skip(level) {
            let mut evaluator = Evaluator::new(ctx, &point, Some(precision), 0);
            let area = match evaluator.value(value)? {
                Evaluation::Value(exact) => {
                    if exact.imaginary.is_zero()
                        && self
                            .square_free
                            .sign_at(&exact.real, run)
                            .map_err(internal)?
                            != 0
                    {
                        return Err(refuted(value, "a rational result is not a root"));
                    }
                    RationalBox {
                        real_lower: exact.real.clone(),
                        real_upper: exact.real.clone(),
                        imaginary_lower: exact.imaginary.clone(),
                        imaginary_upper: exact.imaginary.clone(),
                    }
                }
                Evaluation::Approximate(found) => RationalBox {
                    real_lower: lower(&found.real, run)?,
                    real_upper: upper(&found.real, run)?,
                    imaginary_lower: lower(&found.imaginary, run)?,
                    imaginary_upper: upper(&found.imaginary, run)?,
                },
                _ => continue,
            };
            let mut real = area.imaginary_lower.is_zero() && area.imaginary_upper.is_zero();
            let mut area = widen(&area, real, precision, run)?;
            match self.count_in(&self.square_free, &area, real, run)? {
                Some(0) => return Err(refuted(value, "a result's box holds no root")),
                Some(1) => {}
                _ => continue,
            }
            if !real
                && area.imaginary_lower <= Rational::ZERO
                && area.imaginary_upper >= Rational::ZERO
            {
                // The one root in a box across the axis is real exactly
                // when the axis has a root there.
                if self.count_in(&self.square_free, &area, true, run)? != Some(1) {
                    continue;
                }
                real = true;
                area.imaginary_lower = Rational::ZERO;
                area.imaginary_upper = Rational::ZERO;
            }
            return Ok(Some(Place { area, real, level }));
        }
        Ok(None)
    }

    /// The roots of `factor` in the open box, or on its part of the real
    /// axis.
    fn count_in(
        &self,
        factor: &IntegerPolynomial,
        area: &RationalBox,
        real: bool,
        run: &Run,
    ) -> Result<Option<usize>, Error> {
        decided(if real {
            factor.real_root_count(Some(&area.real_lower), Some(&area.real_upper), run)
        } else {
            factor.complex_root_count(area, run)
        })
    }

    /// The multiplicity of the root at `place`.
    fn multiplicity(&self, place: &Place, run: &Run) -> Result<Option<usize>, Error> {
        if let [(_, multiplicity)] = self.factors.as_slice() {
            return Ok(Some(*multiplicity));
        }
        for (factor, multiplicity) in &self.factors {
            match self.count_in(factor, &place.area, place.real, run)? {
                Some(0) => {}
                Some(_) => return Ok(Some(*multiplicity)),
                None => return Ok(None),
            }
        }
        Ok(None)
    }

    /// Whether the root at `place` has the multiplicity `times`: another one
    /// refutes the list, and `false` leaves it open.
    fn repeats(
        &self,
        ctx: &Ctx<'_>,
        value: Expr,
        place: &Place,
        times: usize,
    ) -> Result<bool, Error> {
        match self.multiplicity(place, ctx.run())? {
            None => Ok(false),
            Some(multiplicity) if multiplicity == times => Ok(true),
            Some(_) => Err(refuted(value, "a root has another multiplicity")),
        }
    }

    /// How the roots of two values are related in root order, with smaller
    /// boxes until that is decided.
    fn relation(
        &self,
        ctx: &Ctx<'_>,
        first: Expr,
        first_place: &mut Place,
        second: Expr,
        second_place: &mut Place,
    ) -> Result<Option<Relation>, Error> {
        loop {
            if let Some(relation) = self.compare(ctx, first_place, second_place)? {
                return Ok(Some(relation));
            }
            let level = first_place.level.max(second_place.level) + 1;
            let (Some(a), Some(b)) = (
                self.locate(ctx, first, level)?,
                self.locate(ctx, second, level)?,
            ) else {
                return Ok(None);
            };
            (*first_place, *second_place) = (a, b);
        }
    }

    fn compare(
        &self,
        ctx: &Ctx<'_>,
        first: &Place,
        second: &Place,
    ) -> Result<Option<Relation>, Error> {
        let run = ctx.run();
        match (first.real, second.real) {
            (true, false) => return Ok(Some(Relation::Before)),
            (false, true) => return Ok(Some(Relation::After)),
            _ => {}
        }
        let (a, b) = (&first.area, &second.area);
        if a.real_upper <= b.real_lower {
            return Ok(Some(Relation::Before));
        }
        if b.real_upper <= a.real_lower {
            return Ok(Some(Relation::After));
        }
        let one_root = |a: &RationalBox| {
            let count = self.count_in(&self.square_free, &hull(a, b), first.real, run)?;
            Ok::<_, Error>(count == Some(1))
        };
        if first.real {
            return Ok(one_root(a)?.then_some(Relation::Same));
        }
        let negative = |area: &RationalBox| area.imaginary_upper <= Rational::ZERO;
        if negative(a) == negative(b) {
            let meet =
                a.imaginary_lower < b.imaginary_upper && b.imaginary_lower < a.imaginary_upper;
            return Ok((meet && one_root(a)?).then_some(Relation::Same));
        }
        // A conjugate pair has equal real parts, and the negative imaginary
        // part comes first.
        let mirrored = a.conjugate();
        let meet = mirrored.imaginary_lower < b.imaginary_upper
            && b.imaginary_lower < mirrored.imaginary_upper;
        if meet && one_root(&mirrored)? {
            return Ok(Some(if negative(a) {
                Relation::Before
            } else {
                Relation::After
            }));
        }
        // Different pairs whose real parts are proved equal.
        let next = ties::transition(ctx, &self.square_free, a, &self.square_free, b)?;
        Ok(next.then_some(Relation::Before))
    }

    /// The number of roots before the one at `place`, with multiplicity.
    /// For a root that is not real, `None` also when other pairs remain in
    /// the strip above and below its box, whose order the count can't tell.
    fn roots_before(
        &self,
        place: &Place,
        multiplicity: usize,
        run: &Run,
    ) -> Result<Option<usize>, Error> {
        let area = &place.area;
        if place.real {
            return self.real_roots_below(Some(&area.real_lower), run);
        }
        // No root is as large as the sum of the coefficients' sizes and 1.
        let mut bound = Integer::ONE;
        for coefficient in self.square_free.coefficients() {
            bound = if coefficient.is_negative() {
                bound.subtract(coefficient)
            } else {
                bound.add(coefficient)
            };
        }
        // Taller than wide: on the diagonals through 0 the imaginary part of
        // a power can vanish, and then a corner decides nothing.
        let side = Rational::from_integer(bound.clone());
        let height = Rational::from_integer(bound.add(&bound).add(&Integer::ONE));
        let strip = |real_lower: Rational, real_upper: &Rational| RationalBox {
            real_lower,
            real_upper: real_upper.clone(),
            imaginary_lower: height.negate(),
            imaginary_upper: height.clone(),
        };
        let nonreal = |factor: &IntegerPolynomial, area: &RationalBox| {
            let all = self.count_in(factor, area, false, run)?;
            let real = self.count_in(factor, area, true, run)?;
            Ok::<_, Error>(all.zip(real).and_then(|(all, real)| all.checked_sub(real)))
        };
        let beside = strip(area.real_lower.clone(), &area.real_upper);
        if nonreal(&self.square_free, &beside)? != Some(2) {
            return Ok(None);
        }
        let Some(mut before) = self.real_roots_below(None, run)? else {
            return Ok(None);
        };
        if area.real_lower > side.negate() {
            let left = strip(side.negate(), &area.real_lower);
            for (factor, multiplicity) in &self.factors {
                let Some(count) = nonreal(factor, &left)? else {
                    return Ok(None);
                };
                before += count * multiplicity;
            }
        }
        if area.imaginary_lower >= Rational::ZERO {
            before += multiplicity;
        }
        Ok(Some(before))
    }
}

/// A count, or `None` where the box does not decide it.
fn decided(count: Result<Option<usize>, PolynomialError>) -> Result<Option<usize>, Error> {
    match count {
        Ok(count) => Ok(count),
        Err(PolynomialError::Undecided) => Ok(None),
        Err(error) => Err(internal(error)),
    }
}

/// An open box around the closed one; one on the real axis stays there.
/// The margins differ, so that no corner of a box around a root with equal
/// parts, such as `(1 + i)/√2` of `x^4 + 1`, is on a diagonal through 0,
/// where the winding count decides nothing.
fn widen(area: &RationalBox, real: bool, precision: u64, run: &Run) -> Result<RationalBox, Error> {
    let margin = Rational::new(Integer::ONE, Integer::ONE.shift_left(precision), run)?;
    let mut wide = RationalBox {
        real_lower: area.real_lower.subtract(&margin, run)?,
        real_upper: area.real_upper.add(&margin, run)?,
        imaginary_lower: Rational::ZERO,
        imaginary_upper: Rational::ZERO,
    };
    if !real {
        let margin = margin.add(&margin, run)?;
        wide.imaginary_lower = area.imaginary_lower.subtract(&margin, run)?;
        wide.imaginary_upper = area.imaginary_upper.add(&margin, run)?;
    }
    Ok(wide)
}

/// The smallest box around both.
fn hull(a: &RationalBox, b: &RationalBox) -> RationalBox {
    RationalBox {
        real_lower: (&a.real_lower).min(&b.real_lower).clone(),
        real_upper: (&a.real_upper).max(&b.real_upper).clone(),
        imaginary_lower: (&a.imaginary_lower).min(&b.imaginary_lower).clone(),
        imaginary_upper: (&a.imaginary_upper).max(&b.imaginary_upper).clone(),
    }
}
