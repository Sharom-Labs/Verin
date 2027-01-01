//! Projection sets and the factors that the sign conditions are built from.

use crate::formula::{Atom, Formula};
use crate::limits::{Limit, Stop, Work};
use crate::polynomial::{self, Polynomial};

/// A polynomial as a sign times a product of factors of the projection.
#[derive(Clone, Debug)]
pub(crate) struct FactorProduct {
    sign: i32,
    /// `(level, index, odd)`: a factor with even multiplicity only matters
    /// where it vanishes.
    factors: Vec<(usize, usize, bool)>,
}

impl FactorProduct {
    /// The sign, from the signs of the factors; `None` for an unknown one.
    /// One zero factor settles the product.
    pub(crate) fn sign(&self, signs: &[Vec<i32>]) -> Option<i32> {
        let mut result = Some(self.sign);
        for &(level, index, odd) in &self.factors {
            match signs.get(level).and_then(|list| list.get(index)) {
                Some(0) => return Some(0),
                Some(&sign) if odd => result = result.map(|value| value * sign),
                Some(_) => {}
                None => result = None,
            }
        }
        result
    }
}

/// Irreducible polynomials, sorted by their last variable, closed under
/// projection, and the formula's polynomials written in them.
#[derive(Clone, Debug)]
pub(crate) struct Projection {
    variable_count: usize,
    /// `levels[k]`: primitive irreducible polynomials with last variable `k`.
    pub(crate) levels: Vec<Vec<Polynomial>>,
    atoms: Vec<(Polynomial, FactorProduct)>,
}

impl Projection {
    /// The projection of the polynomials of `formula`.
    ///
    /// Lazard's projection: leading coefficient, trailing coefficient,
    /// discriminant, and pairwise resultants. With `open_cells_only` the
    /// trailing coefficients are left out: over an open cell on which the
    /// leading coefficients, discriminants, and resultants have no zero, the
    /// number of distinct complex roots is constant, so the real roots are
    /// disjoint continuous functions there.
    pub(crate) fn new(
        variable_count: usize,
        formula: &Formula,
        open_cells_only: bool,
        derivatives_below: usize,
        work: &Work<'_>,
    ) -> Result<Projection, Stop> {
        let mut projection = Projection {
            variable_count,
            levels: vec![Vec::new(); variable_count],
            atoms: Vec::new(),
        };
        for atom in formula.atoms() {
            let p = atom.polynomial();
            if projection.atoms.iter().any(|(known, _)| known == p) {
                continue;
            }
            let product = projection.insert(p, work)?;
            projection.atoms.push((p.clone(), product));
        }
        for level in (0..variable_count).rev() {
            if level < derivatives_below {
                projection.add_derivatives(level, work)?;
            }
            if level > 0 {
                projection.project(level, open_cells_only, work)?;
            }
        }
        Ok(projection)
    }

    /// Adds the irreducible factors of `p`.
    fn insert(&mut self, p: &Polynomial, work: &Work<'_>) -> Result<FactorProduct, Stop> {
        work.run().check()?;
        if let Some(value) = polynomial::constant_value(p) {
            return Ok(FactorProduct {
                sign: value.signum(),
                factors: Vec::new(),
            });
        }
        let factorization = p.factor(work.run())?;
        let mut product = FactorProduct {
            sign: factorization.content.signum(),
            factors: Vec::with_capacity(factorization.factors.len()),
        };
        for (factor, multiplicity) in factorization.factors {
            let Some(level) = polynomial::main_variable(&factor) else {
                if factor.leading_term().is_some_and(|(_, c)| c.is_negative())
                    && multiplicity % 2 == 1
                {
                    product.sign = -product.sign;
                }
                continue;
            };
            let known = self.levels[level].iter().position(|q| *q == factor);
            let index = match known {
                Some(index) => index,
                None => {
                    self.levels[level].push(factor);
                    self.levels[level].len() - 1
                }
            };
            product.factors.push((level, index, multiplicity % 2 == 1));
        }
        let size: usize = self.levels.iter().map(Vec::len).sum();
        if size as u64 > work.limits().projection_polynomials {
            return Err(Stop::Limit(Limit::ProjectionPolynomials));
        }
        Ok(product)
    }

    /// Closes a level under differentiation in its variable. By Thom's lemma
    /// the signs of all derivatives tell the roots apart (Hong's and Brown's
    /// way to a projection that can define every cell), except over a point
    /// where a factor vanishes on the whole line: all its derivatives vanish
    /// there too, while Lazard's lifting still cuts that line. An irreducible
    /// factor does so only over two or more variables.
    fn add_derivatives(&mut self, level: usize, work: &Work<'_>) -> Result<(), Stop> {
        let mut index = 0;
        while index < self.levels[level].len() {
            let mut derivative = self.levels[level][index].clone();
            index += 1;
            loop {
                derivative = derivative.derivative(level, work.run())?;
                if polynomial::degree_in(&derivative, level) == 0 {
                    break;
                }
                self.insert(&derivative, work)?;
            }
            // The leading coefficient is added by the projection.
        }
        Ok(())
    }

    fn project(
        &mut self,
        level: usize,
        open_cells_only: bool,
        work: &Work<'_>,
    ) -> Result<(), Stop> {
        let run = work.run();
        let here = self.levels[level].clone();
        for (index, p) in here.iter().enumerate() {
            self.insert(&polynomial::leading_in(p, level)?, work)?;
            if !open_cells_only {
                let coefficients = polynomial::coefficients_in(p, level)?;
                // Only the variable itself has the trailing coefficient zero.
                if let Some(trailing) = coefficients.first().filter(|c| !c.is_zero()) {
                    self.insert(trailing, work)?;
                }
            }
            if polynomial::degree_in(p, level) >= 2
                && let Some(discriminant) = p.discriminant(level, run)?
            {
                self.insert(&discriminant, work)?;
            }
            for q in &here[index + 1..] {
                let resultant = p.resultant(q, level, run)?;
                self.insert(&resultant, work)?;
            }
        }
        Ok(())
    }

    pub(crate) fn variable_count(&self) -> usize {
        self.variable_count
    }

    /// The truth of `formula` from the signs of the factors known so far.
    pub(crate) fn truth(
        &self,
        formula: &Formula,
        signs: &[Vec<i32>],
    ) -> Result<Option<bool>, Stop> {
        formula.truth(&mut |atom: &Atom| {
            let found = self
                .atoms
                .iter()
                .find(|(known, _)| known == atom.polynomial());
            Ok(found.and_then(|(_, product)| product.sign(signs)))
        })
    }
}
