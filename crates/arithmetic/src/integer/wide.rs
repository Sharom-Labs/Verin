//! Balanced wide products for numeric runtime callers; the extracted
//! arithmetic reference remains available through `Integer::multiply`.

use verin_execution::{Interrupt, Run};

use super::Integer;

mod base;

// Five Toom evaluations pay for themselves only on sufficiently large,
// reasonably balanced operands. Shorter products keep their old path.
const TOOM_LIMBS: usize = 160;
const WIDE_LIMBS: usize = 32;

impl Integer {
    /// A cancellable exact product tuned for wide numerical computations.
    /// The result (including signs and zero) agrees with [`Self::multiply`].
    #[doc(hidden)]
    pub fn multiply_wide(&self, other: &Self, run: &Run) -> Result<Self, Interrupt> {
        multiply(self, other, run)
    }
}

fn multiply(a: &Integer, b: &Integer, run: &Run) -> Result<Integer, Interrupt> {
    let mut left_word = [0];
    let mut right_word = [0];
    let left = a.words(&mut left_word);
    let right = b.words(&mut right_word);
    let aw = left.len();
    let bw = right.len();
    let long = aw.max(bw);
    let short = aw.min(bw);
    if short < WIDE_LIMBS || Integer::prefers_native_product(short, long, run) {
        return a.multiply(b, run);
    }
    let negative = a.is_negative() != b.is_negative();
    // For a lopsided input, balanced blocks can each use Toom.
    if short >= TOOM_LIMBS && long / 2 >= short {
        let (long, short) = if aw >= bw { (left, b) } else { (right, a) };
        let mut out = vec![0; aw + bw];
        let step = aw.min(bw);
        for (i, piece) in long.chunks(step).enumerate() {
            run.check()?;
            let p = multiply(
                &Integer::from_sign_and_limbs(false, piece.to_vec()),
                short,
                run,
            )?;
            base::add_at(&mut out, i * step, &p.magnitude_limbs());
        }
        return Ok(Integer::from_sign_and_limbs(negative, out));
    }
    let n = long.div_ceil(3);
    if short < TOOM_LIMBS || short <= 2 * n {
        let magnitude = if std::ptr::eq(a, b) {
            base::square(left, run)?
        } else {
            base::multiply(left, right, run)?
        };
        return Ok(Integer::from_sign_magnitude(negative, magnitude));
    }
    run.check()?;
    let parts = |x: &Integer| {
        let limbs = x.magnitude_limbs();
        [
            Integer::from_sign_and_limbs(false, limbs[..n].to_vec()),
            Integer::from_sign_and_limbs(false, limbs[n..2 * n].to_vec()),
            Integer::from_sign_and_limbs(false, limbs[2 * n..].to_vec()),
        ]
    };
    let [a0, a1, a2] = parts(a);
    let square = std::ptr::eq(a, b);
    let right_parts = (!square).then(|| parts(b));
    let (b0, b1, b2) = match &right_parts {
        Some([b0, b1, b2]) => (b0, b1, b2),
        None => (&a0, &a1, &a2),
    };
    let a02 = a0.add(&a2);
    let b02 = (!square).then(|| b0.add(b2));

    // Regard each magnitude as a quadratic in B=2^(64n). Its product
    // has five coefficients, recovered exactly by interpolation at
    // 0, 1, -1, 2 and infinity.
    let c0 = multiply(&a0, b0, run)?;
    let c4 = multiply(&a2, b2, run)?;
    let ap = a02.add(&a1);
    let am = a02.subtract(&a1);
    let at = a0.add(&a1.shift_left(1)).add(&a2.shift_left(2));
    let (plus, minus, twice) = if let Some(b02) = b02 {
        (
            multiply(&ap, &b02.add(b1), run)?,
            multiply(&am, &b02.subtract(b1), run)?,
            multiply(&at, &b0.add(&b1.shift_left(1)).add(&b2.shift_left(2)), run)?,
        )
    } else {
        (
            multiply(&ap, &ap, run)?,
            multiply(&am, &am, run)?,
            multiply(&at, &at, run)?,
        )
    };
    let c2 = shr(&plus.add(&minus), 1).subtract(&c0).subtract(&c4);
    let odd = shr(&plus.subtract(&minus), 1);
    let at_two = shr(
        &twice
            .subtract(&c0)
            .subtract(&c2.shift_left(2))
            .subtract(&c4.shift_left(4)),
        1,
    );
    // odd = c1 + c3 and at_two = c1 + 4*c3, so the division is exact.
    let c3 = divide_by_three(&at_two.subtract(&odd));
    let c1 = odd.subtract(&c3);
    let mut result = vec![0; aw + bw];
    for (i, digit) in [c0, c1, c2, c3, c4].into_iter().enumerate() {
        // Each partial sum is no greater than the final product.
        base::add_at(&mut result, i * n, &digit.magnitude_limbs());
    }
    Ok(Integer::from_sign_and_limbs(negative, result))
}

fn shr(x: &Integer, bits: u64) -> Integer {
    x.shift_right_toward_zero(bits)
}

fn divide_by_three(x: &Integer) -> Integer {
    debug_assert!(!x.is_negative());
    let mut word = [0];
    let mut words = x.words(&mut word).to_vec();
    let mut carry = 0u64;
    for limb in words.iter_mut().rev() {
        // 2^32 ≡ 1 (mod 3). Both carry-extended half-limbs fit in u64.
        let hi = (carry << 32) | (*limb >> 32);
        let lo = ((hi % 3) << 32) | u64::from(*limb as u32);
        *limb = ((hi / 3) << 32) | (lo / 3);
        carry = lo % 3;
    }
    debug_assert_eq!(carry, 0);
    Integer::from_sign_and_limbs(false, words)
}
