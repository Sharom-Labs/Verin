//! Seeded random choices.

pub struct Random(pub u64);

impl Random {
    pub fn below(&mut self, count: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (self.0 >> 33) as usize % count
    }

    /// Between -3 and 3, and not near an integer multiple of 1/2.
    pub fn coordinate(&mut self) -> f64 {
        let cell = self.below(12) as f64 - 6.0;
        (cell + 0.1 + 0.8 * self.below(1 << 20) as f64 / f64::from(1 << 20)) / 2.0
    }
}
