//! Ownership-aware variants of integer kernels for unverified search code.

use verin_execution::{Interrupt, Run};

use super::{Integer, Representation};
use crate::magnitude;

impl Integer {
    /// Multiply by `other`, reusing an owned magnitude for a one-limb factor.
    pub fn multiply_assign(&mut self, other: &Integer, run: &Run) -> Result<(), Interrupt> {
        let mut word = [0];
        if let &[factor] = other.words(&mut word)
            && let Representation::Big { negative, limbs } = &mut self.representation
        {
            let sign = *negative != other.is_negative();
            if factor != 1 {
                magnitude::multiply_add_limb(limbs, factor, 0);
            }
            self.representation =
                Integer::from_sign_magnitude(sign, std::mem::take(limbs)).representation;
        } else {
            *self = self.multiply(other, run)?;
        }
        Ok(())
    }
}
