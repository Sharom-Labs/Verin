//! Powers by repeated squaring.

use cedar_execution::{Interrupt, Run};

use super::Integer;

impl Integer {
    /// `self` to the power `exponent`; `0^0` is 1.
    pub fn power(&self, exponent: u32, run: &Run) -> Result<Integer, Interrupt> {
        self.power_checked(exponent as u64, run)
    }

    /// Left-to-right binary powering, checking `run` at every squaring.
    pub(crate) fn power_checked(&self, exponent: u64, run: &Run) -> Result<Integer, Interrupt> {
        if exponent == 0 {
            return Ok(Integer::ONE);
        }
        match self {
            Integer::Small(0) | Integer::Small(1) => return Ok(self.clone()),
            Integer::Small(-1) => {
                return Ok(if exponent.is_multiple_of(2) {
                    Integer::ONE
                } else {
                    self.clone()
                });
            }
            _ => {}
        }
        let mut bit = 63;
        while (exponent >> bit) & 1 == 0 {
            bit -= 1;
        }
        let mut result = self.clone();
        while bit > 0 {
            bit -= 1;
            run.check()?;
            result = result.multiply(&result, run)?;
            if (exponent >> bit) & 1 == 1 {
                result = result.multiply(self, run)?;
            }
        }
        Ok(result)
    }
}
