//! Residue-field arithmetic for an irreducible characteristic factor.

use verin_execution::Run;
use verin_kernel::{Error, ErrorKind, Rational};
use verin_polynomials::{PolynomialError, RationalPolynomial};

pub(super) type Scalar = RationalPolynomial;

pub(super) fn polynomial_error(error: PolynomialError) -> Error {
    match error {
        PolynomialError::Interrupted(interrupt) => interrupt.into(),
        PolynomialError::Undecided => Error::new(ErrorKind::PrecisionNotReached, error.to_string()),
        _ => Error::new(ErrorKind::Internal, error.to_string()),
    }
}

pub(super) struct Field<'a> {
    modulus: &'a Scalar,
    pub(super) run: &'a Run,
}

impl<'a> Field<'a> {
    pub(super) fn new(modulus: &'a Scalar, run: &'a Run) -> Self {
        Self { modulus, run }
    }

    pub(super) fn one() -> Scalar {
        Scalar::constant(Rational::ONE)
    }

    pub(super) fn root(&self) -> Result<Scalar, Error> {
        self.reduce(Scalar::variable())
    }

    fn reduce(&self, value: Scalar) -> Result<Scalar, Error> {
        if value.degree() < self.modulus.degree() {
            return Ok(value);
        }
        Ok(value
            .divide_with_remainder(self.modulus, self.run)
            .map_err(polynomial_error)?
            .1)
    }

    pub(super) fn multiply(&self, a: &Scalar, b: &Scalar) -> Result<Scalar, Error> {
        self.reduce(a.multiply(b, self.run)?)
    }

    pub(super) fn inverse(&self, a: &Scalar) -> Result<Scalar, Error> {
        if a.degree() == Some(0) {
            return Ok(Scalar::constant(
                Rational::ONE.divide(&a.coefficient(0), self.run)?,
            ));
        }
        // Extended Euclid, tracking only the coefficient of a. A nonzero
        // residue is invertible because the modulus is irreducible.
        let (mut r0, mut r1) = (self.modulus.clone(), a.clone());
        let (mut s0, mut s1) = (Scalar::zero(), Self::one());
        while !r1.is_zero() {
            self.run.check()?;
            let (q, rem) = r0
                .divide_with_remainder(&r1, self.run)
                .map_err(polynomial_error)?;
            (r0, r1) = (r1, rem);
            let next = s0.subtract(&q.multiply(&s1, self.run)?, self.run)?;
            (s0, s1) = (s1, next);
        }
        if r0.degree() != Some(0) {
            return Err(Error::new(
                ErrorKind::Internal,
                "noninvertible spectral residue",
            ));
        }
        self.reduce(s0.scale(
            &Rational::ONE.divide(&r0.coefficient(0), self.run)?,
            self.run,
        )?)
    }

    pub(super) fn apply(&self, matrix: &[Vec<Scalar>], v: &[Scalar]) -> Result<Vec<Scalar>, Error> {
        matrix
            .iter()
            .map(|row| {
                self.run.check()?;
                let mut sum = Scalar::zero();
                for (a, b) in row.iter().zip(v) {
                    if !a.is_zero() && !b.is_zero() {
                        sum = sum.add(&self.multiply(a, b)?, self.run)?;
                    }
                }
                Ok(sum)
            })
            .collect()
    }

    pub(super) fn kernel(&self, rows: &[Vec<Scalar>], n: usize) -> Result<Vec<Vec<Scalar>>, Error> {
        let mut echelon = Span::new(n);
        for row in rows {
            echelon.insert(self, row.clone())?;
        }
        let mut basis = Vec::new();
        for free in 0..n {
            self.run.check()?;
            if echelon.rows[free].is_some() {
                continue;
            }
            let mut v = vec![Scalar::zero(); n];
            v[free] = Self::one();
            for (pivot, row) in echelon.rows.iter().enumerate().rev() {
                let Some(row) = row else { continue };
                let mut entry = Scalar::zero();
                for (a, b) in row[pivot + 1..].iter().zip(&v[pivot + 1..]) {
                    if !a.is_zero() && !b.is_zero() {
                        entry = entry.subtract(&self.multiply(a, b)?, self.run)?;
                    }
                }
                v[pivot] = entry;
            }
            basis.push(v);
        }
        Ok(basis)
    }
}

/// An incremental independent span, kept in normalized row echelon form.
pub(super) struct Span {
    rows: Vec<Option<Vec<Scalar>>>,
}

impl Span {
    pub(super) fn new(n: usize) -> Self {
        Self {
            rows: vec![None; n],
        }
    }

    pub(super) fn insert(&mut self, field: &Field<'_>, mut v: Vec<Scalar>) -> Result<bool, Error> {
        for (pivot, row) in self.rows.iter_mut().enumerate() {
            field.run.check()?;
            if v[pivot].is_zero() {
                continue;
            }
            let entry = v[pivot].clone();
            if let Some(row) = row {
                v[pivot] = Scalar::zero();
                for (value, coefficient) in v[pivot + 1..].iter_mut().zip(&row[pivot + 1..]) {
                    if !coefficient.is_zero() {
                        *value =
                            value.subtract(&field.multiply(&entry, coefficient)?, field.run)?;
                    }
                }
            } else {
                let inverse = field.inverse(&entry)?;
                v[pivot] = Field::one();
                for value in &mut v[pivot + 1..] {
                    if !value.is_zero() {
                        *value = field.multiply(value, &inverse)?;
                    }
                }
                *row = Some(v);
                return Ok(true);
            }
        }
        Ok(false)
    }
}
