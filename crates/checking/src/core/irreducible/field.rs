//! The finite-field check trusts neither the division remainder nor the
//! extended Euclidean algorithm. Their outputs are just hints to replay.

use verin_execution::Run;
use verin_polynomials::{ModularPolynomial as Mod, PolynomialError};

use super::frobenius::{self, Frobenius};
use super::{modular_bezout, modular_reduction};

/// Representation and storage check only. In particular, this does not
/// assert anything about how a quotient or Bézout cofactor was produced.
fn canonical(f: &Mod, p: u64) -> bool {
    let coefficients = f.coefficients();
    if f.modulus().value() != p || coefficients.len() > 65 {
        return false;
    }
    let length = coefficients.len();
    if length > 0 && coefficients[length - 1] == 0 {
        return false;
    }
    let mut i = 0;
    while i < length {
        if coefficients[i] >= p {
            return false;
        }
        i += 1;
    }
    true
}

fn checked_bezout(f: &Mod, d: &Mod, a: &Mod, b: &Mod, run: &Run) -> Result<bool, PolynomialError> {
    let p = f.modulus().value();
    if !canonical(f, p) || !canonical(d, p) || !canonical(a, p) || !canonical(b, p) {
        return Err(PolynomialError::Undecided);
    }
    modular_bezout(f, d, a, b, run)
}

pub(crate) trait FieldHints {
    fn reduction(
        &self,
        a: &Mod,
        b: &Mod,
        f: &Mod,
        run: &Run,
    ) -> Result<(Mod, Mod), PolynomialError>;
    fn cofactors(&self, f: &Mod, g: &Mod, run: &Run) -> Result<(Mod, Mod), PolynomialError>;
}

struct FieldTest<'a, H> {
    f: &'a Mod,
    hints: &'a H,
    run: &'a Run,
}

impl<H: FieldHints> Frobenius<Mod, PolynomialError> for FieldTest<'_, H> {
    fn product(&self, a: &Mod, b: &Mod) -> Result<Option<Mod>, PolynomialError> {
        let (q, r) = self.hints.reduction(a, b, self.f, self.run)?;
        let p = self.f.modulus().value();
        if !canonical(a, p)
            || !canonical(b, p)
            || !canonical(self.f, p)
            || !canonical(&q, p)
            || !canonical(&r, p)
        {
            return Err(PolynomialError::Undecided);
        }
        if modular_reduction(a, b, self.f, &q, &r, self.run)? {
            Ok(Some(r))
        } else {
            Ok(None)
        }
    }

    fn coprime_difference(&self, power: &Mod, variable: &Mod) -> Result<bool, PolynomialError> {
        let difference = power.subtract(variable)?;
        let (a, b) = self.hints.cofactors(self.f, &difference, self.run)?;
        checked_bezout(self.f, &difference, &a, &b, self.run)
    }
}

pub(crate) fn accepts<H: FieldHints>(
    f: &Mod,
    one: &Mod,
    variable: &Mod,
    characteristic: u64,
    tests: usize,
    hints: &H,
    run: &Run,
) -> Result<bool, PolynomialError> {
    frobenius::accepts(
        &FieldTest { f, hints, run },
        one,
        variable,
        characteristic,
        tests,
    )
}

pub(crate) fn separable<H: FieldHints>(
    f: &Mod,
    hints: &H,
    run: &Run,
) -> Result<bool, PolynomialError> {
    let derivative = f.derivative();
    let (a, b) = hints.cofactors(f, &derivative, run)?;
    checked_bezout(f, &derivative, &a, &b, run)
}
