//! Removing an existential quantifier by substituting test points.
//!
//! Loos and Weispfenning, "Applying linear quantifier elimination" (1993), and
//! Weispfenning, "Quantifier elimination for real algebra: the quadratic case
//! and beyond" (1997). For fixed values of the other variables the solutions
//! in `x` form finitely many intervals. If there are any, either they reach to
//! minus infinity, or some interval has a left end `e`. When `e` belongs to
//! it, an atom that admits the sign zero becomes true at `e`, so `e` is a root
//! of its polynomial; when it doesn't, an atom that excludes zero becomes true
//! right after `e`. So minus infinity, `e` for atoms of the first kind, and
//! `e + ε` for atoms of the second kind are enough. Roots are written down for
//! degree one and two, under the conditions that make them exist.

mod root;

use root::RootExpression;

use crate::counted;
use crate::formula::{Atom, Formula};
use crate::limits::{Stop, Work};
use crate::polynomial::{self, Polynomial};
use crate::sign_set::SignSet;

/// Largest number of terms for which a polynomial is split into factors to
/// make room for substitution.
const MAXIMUM_TERMS_TO_FACTOR: usize = 400;

/// A formula without `x_variable` that holds where `formula` holds for some
/// real `x_variable`; `None` when a polynomial has an irreducible factor of
/// degree above two in it.
pub(crate) fn eliminate_exists(
    formula: &Formula,
    variable: usize,
    work: &Work<'_>,
) -> Result<Option<Formula>, Stop> {
    if !formula.mentions(variable) {
        return Ok(Some(formula.clone()));
    }
    // "There is" goes past "or", and past parts that don't mention x.
    match formula {
        Formula::Any(parts) => {
            let mut results = Vec::with_capacity(parts.len());
            for part in parts {
                let Some(result) = eliminate_exists(part, variable, work)? else {
                    return Ok(None);
                };
                if result == Formula::True {
                    return Ok(Some(Formula::True));
                }
                results.push(result);
            }
            return Ok(Some(Formula::any(results)));
        }
        Formula::All(parts) => {
            let (with, mut without): (Vec<Formula>, Vec<Formula>) = parts
                .iter()
                .cloned()
                .partition(|part| part.mentions(variable));
            if !without.is_empty() {
                let Some(result) = eliminate_exists(&Formula::all(with), variable, work)? else {
                    return Ok(None);
                };
                without.push(result);
                return Ok(Some(Formula::all(without)));
            }
        }
        _ => {}
    }
    let Some(points) = test_points(formula, variable, work)? else {
        return Ok(None);
    };
    let mut results = Vec::with_capacity(points.len());
    for point in points {
        let mut parts = point.guards.clone();
        let substituted = formula.map_atoms(&mut |atom| {
            work.substituted_atoms(1)?;
            point.place.substitute(atom, variable, work)
        })?;
        parts.push(substituted);
        let result = tidy(&Formula::all(parts), work)?;
        if result == Formula::True {
            return Ok(Some(Formula::True));
        }
        work.substituted_atoms(result.atoms().len() as u64)?;
        results.push(result);
    }
    Ok(Some(Formula::any(results)))
}

/// A value for the variable, perhaps an ideal one.
enum TestPlace {
    MinusInfinity,
    Root(RootExpression),
    /// Right after a root.
    AfterRoot(RootExpression),
}

struct TestPoint {
    guards: Vec<Formula>,
    place: TestPlace,
}

/// The test points, each root with the conditions under which it exists.
fn test_points(
    formula: &Formula,
    variable: usize,
    work: &Work<'_>,
) -> Result<Option<Vec<TestPoint>>, Stop> {
    // (polynomial, whether its roots are taken, whether right after them)
    let mut sources: Vec<(Polynomial, bool, bool)> = Vec::new();
    for atom in formula.atoms() {
        if polynomial::degree_in(atom.polynomial(), variable) == 0 {
            continue;
        }
        let p = atom.polynomial();
        let pieces = if polynomial::degree_in(p, variable) <= 2 {
            vec![p.clone()]
        } else if p.terms().len() <= MAXIMUM_TERMS_TO_FACTOR {
            counted::factor(p, work)?
                .factors
                .into_iter()
                .map(|(q, _)| q)
                .collect()
        } else {
            return Ok(None);
        };
        let includes_zero = atom.signs().contains(0);
        for piece in pieces {
            match polynomial::degree_in(&piece, variable) {
                0 => continue,
                1 | 2 => {}
                _ => return Ok(None),
            }
            match sources.iter_mut().find(|(known, _, _)| *known == piece) {
                Some((_, at, after)) => {
                    *at |= includes_zero;
                    *after |= !includes_zero;
                }
                None => sources.push((piece, includes_zero, !includes_zero)),
            }
        }
    }
    let mut points = vec![TestPoint {
        guards: Vec::new(),
        place: TestPlace::MinusInfinity,
    }];
    for (p, at, after) in sources {
        for (guards, root) in RootExpression::roots(&p, variable, work)? {
            if at {
                points.push(TestPoint {
                    guards: guards.clone(),
                    place: TestPlace::Root(root.clone()),
                });
            }
            if after {
                points.push(TestPoint {
                    guards,
                    place: TestPlace::AfterRoot(root),
                });
            }
        }
    }
    Ok(Some(points))
}

impl TestPlace {
    fn substitute(&self, atom: &Atom, variable: usize, work: &Work<'_>) -> Result<Formula, Stop> {
        let p = atom.polynomial();
        if polynomial::degree_in(p, variable) == 0 {
            return Ok(Formula::Atom(atom.clone()));
        }
        match self {
            TestPlace::MinusInfinity => at_minus_infinity(p, atom.signs(), variable, work),
            TestPlace::Root(root) => root.condition(p, atom.signs(), variable, work),
            TestPlace::AfterRoot(root) => right_after(root, p, atom.signs(), variable, work),
        }
    }
}

/// The sign for all sufficiently small `x`: that of the first coefficient
/// that isn't zero, turned around for odd powers.
fn at_minus_infinity(
    p: &Polynomial,
    signs: SignSet,
    variable: usize,
    work: &Work<'_>,
) -> Result<Formula, Stop> {
    let run = work.run();
    let coefficients = polynomial::coefficients_in(p, variable)?;
    let mut result = Formula::False;
    for (power, coefficient) in coefficients.iter().enumerate() {
        // result: the condition for the terms of lower degree alone.
        if power == 0 {
            result = Formula::sign(coefficient, signs, run)?;
            continue;
        }
        let here = if power % 2 == 1 {
            signs.reflect()
        } else {
            signs
        };
        let here = here.intersection(SignSet::NONZERO);
        result = Formula::any(vec![
            Formula::sign(coefficient, here, run)?,
            Formula::all(vec![
                Formula::sign(coefficient, SignSet::ZERO, run)?,
                result,
            ]),
        ]);
    }
    Ok(result)
}

/// The sign right after a root: that of the first derivative that isn't zero
/// there.
fn right_after(
    root: &RootExpression,
    p: &Polynomial,
    signs: SignSet,
    variable: usize,
    work: &Work<'_>,
) -> Result<Formula, Stop> {
    let run = work.run();
    let mut derivatives = vec![p.clone()];
    let mut last = p.clone();
    while polynomial::degree_in(&last, variable) > 0 {
        last = last.derivative(variable, run)?;
        derivatives.push(last.clone());
    }
    // The last one is free of x: zero there means zero everywhere.
    let mut result = Formula::sign(&last, signs, run)?;
    derivatives.pop();
    for derivative in derivatives.iter().rev() {
        let nonzero = signs.intersection(SignSet::NONZERO);
        result = Formula::any(vec![
            root.condition(derivative, nonzero, variable, work)?,
            Formula::all(vec![
                root.condition(derivative, SignSet::ZERO, variable, work)?,
                result,
            ]),
        ]);
    }
    Ok(result)
}

/// Equivalent conditions of lower degree: repeated factors count once where
/// only zero matters, and even powers leave the sign alone.
pub(crate) fn tidy(formula: &Formula, work: &Work<'_>) -> Result<Formula, Stop> {
    let run = work.run();
    formula.map_atoms(&mut |atom| {
        let p = atom.polynomial();
        if p.terms().len() > MAXIMUM_TERMS_TO_FACTOR || p.total_degree().unwrap_or(0) < 2 {
            return Ok(Formula::Atom(atom.clone()));
        }
        let (content, factors) = counted::square_free_decomposition(p, work)?;
        if factors.iter().all(|(_, multiplicity)| *multiplicity == 1) {
            return Ok(Formula::Atom(atom.clone()));
        }
        let one = polynomial::one(p.variable_count());
        let (mut odd, mut even) = (one.clone(), one);
        for (factor, multiplicity) in &factors {
            if multiplicity % 2 == 1 {
                odd = counted::multiply(&odd, factor, work)?;
            } else {
                even = counted::multiply(&even, factor, work)?;
            }
        }
        if content.is_negative() {
            odd = odd.negate();
        }
        let signs = atom.signs();
        // p = odd * (a square that vanishes exactly where `even` does).
        let nonzero_part = Formula::all(vec![
            Formula::sign(&odd, signs.intersection(SignSet::NONZERO), run)?,
            Formula::sign(&even, SignSet::NONZERO, run)?,
        ]);
        if !signs.contains(0) {
            return Ok(nonzero_part);
        }
        if signs == SignSet::ZERO {
            return Ok(Formula::sign(
                &counted::multiply(&odd, &even, work)?,
                SignSet::ZERO,
                run,
            )?);
        }
        // With zero allowed: the odd part has an allowed sign, or even = 0.
        Ok(Formula::any(vec![
            Formula::sign(&odd, signs, run)?,
            Formula::sign(&even, SignSet::ZERO, run)?,
        ]))
    })
}
