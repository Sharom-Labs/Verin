//! The finite-field check trusts neither the division remainder nor the
//! extended Euclidean algorithm. Their outputs are just hints to replay.

use cedar_execution::Run;
use cedar_polynomials::{ModularPolynomial as Mod, PolynomialError};

use super::frobenius::{self, Frobenius};
use super::{modular_bezout, modular_reduction};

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
        if modular_reduction(a, b, self.f, &q, &r, self.run)? {
            Ok(Some(r))
        } else {
            Ok(None)
        }
    }

    fn coprime_difference(&self, power: &Mod, variable: &Mod) -> Result<bool, PolynomialError> {
        let difference = power.subtract(variable)?;
        let (a, b) = self.hints.cofactors(self.f, &difference, self.run)?;
        modular_bezout(self.f, &difference, &a, &b, self.run)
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
    modular_bezout(f, &derivative, &a, &b, run)
}
