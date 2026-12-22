//! Rounded complex convolution with a precision bound that guarantees exact
//! integer coefficients. See the error budget below. The modular transform
//! remains available when the bound or the radix layout does not fit.

use std::f64::consts::FRAC_PI_2;

use verin_execution::{Interrupt, Run};

const CHECK: usize = 4096;
const MAX_ORDER: usize = 1 << 18;

#[derive(Clone, Copy)]
pub(super) struct Layout {
    bits: usize,
    pub(super) order: usize,
}

pub(super) fn layout(a: usize, b: usize) -> Option<Layout> {
    let width = a.max(b).checked_mul(64)?;
    for bits in (10..=18).rev() {
        let digits = width / bits + 1;
        let order = digits.max(4).checked_next_power_of_two()?;
        if order > MAX_ORDER {
            return None;
        }
        let digit = 1u128 << (bits - 1);
        // At most 512*u*(log2(order)+2)*||a||₂*||b||₂ absolute error,
        // u = 2^-53 (nearest binary64 rounding). Keep it below 1/4.
        // The larger digit count bounds the geometric mean of the counts.
        if 512 * u128::from(order.ilog2() + 2) * digits as u128 * digit * digit < 1 << 51 {
            return Some(Layout { bits, order });
        }
    }
    None
}

#[derive(Clone, Copy, Default)]
struct C {
    re: f64,
    im: f64,
}

impl C {
    const ONE: Self = Self { re: 1., im: 0. };

    #[inline(always)]
    fn add(self, b: Self) -> Self {
        Self {
            re: self.re + b.re,
            im: self.im + b.im,
        }
    }

    #[inline(always)]
    fn sub(self, b: Self) -> Self {
        Self {
            re: self.re - b.re,
            im: self.im - b.im,
        }
    }

    #[inline(always)]
    fn mul(self, b: Self) -> Self {
        Self {
            re: self.re.mul_add(b.re, -(self.im * b.im)),
            im: self.re.mul_add(b.im, self.im * b.re),
        }
    }

    #[inline(always)]
    fn conj(self) -> Self {
        Self {
            re: self.re,
            im: -self.im,
        }
    }

    #[inline(always)]
    fn times_i<const INVERSE: bool>(self) -> Self {
        if INVERSE {
            Self {
                re: self.im,
                im: -self.re,
            }
        } else {
            Self {
                re: -self.im,
                im: self.re,
            }
        }
    }
}

// Taylor on [0, π/4]. The remainders of degrees 18 and 19 are both
// < 2^-66. Absolute coefficient sums are bounded by cosh(π/4) < 1.33
// and sinh(π/4) < 0.88. Including coefficient, squared-argument and
// final rounding (Horner with fused operations), and the angle computed
// from a rounded π/2, the error in the complex root is <14u. Two such roots can
// be multiplied with total error <32u.
fn first_octant(x: f64) -> C {
    const COS: [f64; 9] = [
        -1. / 2.,
        1. / 24.,
        -1. / 720.,
        1. / 40320.,
        -1. / 3628800.,
        1. / 479001600.,
        -1. / 87178291200.,
        1. / 20922789888000.,
        -1. / 6402373705728000.,
    ];
    const SIN: [f64; 9] = [
        -1. / 6.,
        1. / 120.,
        -1. / 5040.,
        1. / 362880.,
        -1. / 39916800.,
        1. / 6227020800.,
        -1. / 1307674368000.,
        1. / 355687428096000.,
        -1. / 121645100408832000.,
    ];
    let z = x * x;
    let horner = |p: [f64; 9]| {
        p.into_iter()
            .rev()
            .reduce(|a, c| a.mul_add(z, c))
            .unwrap()
            .mul_add(z, 1.)
    };
    C {
        re: horner(COS),
        im: x * horner(SIN),
    }
}

struct Plan {
    twist: Vec<C>,
    stages: Vec<Vec<[C; 3]>>,
}

impl Plan {
    fn new(n: usize, run: &Run) -> Result<Self, Interrupt> {
        let mut twist = vec![C::ONE; n];
        let step = FRAC_PI_2 / n as f64;
        // Compute a short table and multiply two independently evaluated
        // roots, rather than accumulating error along a recurrence.
        const TILE: usize = 64;
        let fine: [C; TILE] = std::array::from_fn(|j| first_octant(step * j.min(n / 2) as f64));
        for (block, roots) in twist[..=n / 2].chunks_mut(TILE).enumerate() {
            if block.is_multiple_of(CHECK / TILE) {
                run.check()?;
            }
            let coarse = first_octant(step * (block * TILE) as f64);
            for (dst, &offset) in roots.iter_mut().zip(&fine) {
                *dst = coarse.mul(offset);
            }
        }
        for j in n / 2 + 1..n {
            if j.is_multiple_of(CHECK) {
                run.check()?;
            }
            let v = twist[n - j];
            twist[j] = C { re: v.im, im: v.re };
        }
        let mut width = n;
        let mut stages = Vec::new();
        while width >= 16 {
            let stride = 4 * n / width;
            let at = |j: usize| match j / n {
                0 => twist[j],
                1 => twist[j - n].times_i::<false>(),
                _ => {
                    let v = twist[j - 2 * n];
                    C {
                        re: -v.re,
                        im: -v.im,
                    }
                }
            };
            let mut roots = Vec::with_capacity(width / 4);
            for j in 0..width / 4 {
                if j.is_multiple_of(CHECK) {
                    run.check()?;
                }
                let t = j * stride;
                roots.push([at(t), at(2 * t), at(3 * t)]);
            }
            stages.push(roots);
            width /= 4;
        }
        Ok(Self { twist, stages })
    }
}

#[inline(always)]
fn butterfly<const INVERSE: bool>(a: C, b: C, c: C, d: C) -> [C; 4] {
    let ac = a.add(c);
    let bd = b.add(d);
    let ac_diff = a.sub(c);
    let bd_diff = b.sub(d).times_i::<INVERSE>();
    [
        ac.add(bd),
        ac_diff.add(bd_diff),
        ac.sub(bd),
        ac_diff.sub(bd_diff),
    ]
}

fn stage<const INVERSE: bool>(
    data: &mut [C],
    roots: &[[C; 3]],
    run: &Run,
) -> Result<(), Interrupt> {
    let quarter = roots.len();
    let width = 4 * quarter;
    for batch in data.chunks_mut(width.max(CHECK)) {
        run.check()?;
        for tile in batch.chunks_exact_mut(width) {
            let (ab, cd) = tile.split_at_mut(2 * quarter);
            let (a, b) = ab.split_at_mut(quarter);
            let (c, d) = cd.split_at_mut(quarter);
            [a[0], b[0], c[0], d[0]] = butterfly::<INVERSE>(a[0], b[0], c[0], d[0]);
            for ((((a, b), c), d), w) in a[1..]
                .chunks_mut(CHECK)
                .zip(b[1..].chunks_mut(CHECK))
                .zip(c[1..].chunks_mut(CHECK))
                .zip(d[1..].chunks_mut(CHECK))
                .zip(roots[1..].chunks(CHECK))
            {
                if quarter > CHECK {
                    run.check()?;
                }
                for ((((a, b), c), d), &[w1, w2, w3]) in a.iter_mut().zip(b).zip(c).zip(d).zip(w) {
                    if INVERSE {
                        [*a, *b, *c, *d] = butterfly::<true>(
                            *a,
                            b.mul(w1.conj()),
                            c.mul(w2.conj()),
                            d.mul(w3.conj()),
                        );
                    } else {
                        let [x, y, z, t] = butterfly::<false>(*a, *b, *c, *d);
                        [*a, *b, *c, *d] = [x, y.mul(w1), z.mul(w2), t.mul(w3)];
                    }
                }
            }
        }
    }
    Ok(())
}

fn terminal<const INVERSE: bool>(data: &mut [C], run: &Run) -> Result<(), Interrupt> {
    const DIAGONAL: f64 = std::f64::consts::FRAC_1_SQRT_2;
    if data.len().ilog2().is_multiple_of(2) {
        for batch in data.chunks_mut(CHECK) {
            run.check()?;
            for block in batch.as_chunks_mut::<4>().0 {
                let [a, b, c, d] = *block;
                *block = butterfly::<INVERSE>(a, b, c, d);
            }
        }
    } else {
        let diagonal = C {
            re: DIAGONAL,
            im: DIAGONAL,
        };
        let odd = diagonal.times_i::<false>();
        let pair = |a: C, b: C| [a.add(b), a.sub(b)];
        for batch in data.chunks_mut(CHECK) {
            run.check()?;
            for block in batch.as_chunks_mut::<8>().0 {
                let [a, b, c, d, e, f, g, h] = *block;
                if INVERSE {
                    let [a, b] = pair(a, b);
                    let [c, d] = pair(c, d);
                    let [e, f] = pair(e, f);
                    let [g, h] = pair(g, h);
                    let [q, r, s, t] = butterfly::<true>(a, c, e, g);
                    let [u, v, w, x] = butterfly::<true>(
                        b,
                        d.mul(diagonal.conj()),
                        f.times_i::<true>(),
                        h.mul(odd.conj()),
                    );
                    *block = [q, u, r, v, s, w, t, x];
                } else {
                    let [q, r, s, t] = butterfly::<false>(a, c, e, g);
                    let [u, v, w, x] = butterfly::<false>(b, d, f, h);
                    let [a, b] = pair(q, u);
                    let [c, d] = pair(r, v.mul(diagonal));
                    let [e, f] = pair(s, w.times_i::<false>());
                    let [g, h] = pair(t, x.mul(odd));
                    *block = [a, b, c, d, e, f, g, h];
                }
            }
        }
    }
    Ok(())
}

fn forward(limbs: &[u64], bits: usize, plan: &Plan, run: &Run) -> Result<Vec<C>, Interrupt> {
    let mut data = vec![C::default(); plan.twist.len()];
    let mut coefficients = data.iter_mut().zip(&plan.twist);
    let mut pending = 0u128;
    let mut held = 0;
    let base = 1i64 << bits;
    let mask = base - 1;
    let mut carry = 0;
    for block in limbs.chunks(CHECK) {
        run.check()?;
        for &limb in block {
            pending |= u128::from(limb) << held;
            held += 64;
            while held >= bits {
                let (dst, w) = coefficients.next().unwrap();
                let digit = (pending as i64 & mask) + carry;
                carry = i64::from(digit > base / 2);
                let digit = (digit - carry * base) as f64;
                *dst = C {
                    re: digit * w.re,
                    im: digit * w.im,
                };
                pending >>= bits;
                held -= bits;
            }
        }
    }
    if pending != 0 || carry != 0 {
        let (dst, w) = coefficients.next().unwrap();
        let digit = pending as f64 + carry as f64;
        *dst = C {
            re: digit * w.re,
            im: digit * w.im,
        };
    }
    for roots in &plan.stages {
        stage::<false>(&mut data, roots, run)?;
    }
    terminal::<false>(&mut data, run)?;
    Ok(data)
}

// Accuracy (binary64 nearest rounding, normal intermediates, u=2^-53):
// a complex multiply incurs <3u*|x|*|y| error. Addition/subtraction
// incurs <=u*(|x|+|y|). Twists and twiddles differ from their unit roots
// by <32u. Each radix-2 layer, or half of the fused radix-4 budget, can
// therefore be charged 64u, both in the scaled 2-norm and in the
// componentwise absolute butterfly (replace +/- by sums of magnitudes).
// For l=log₂ N, the forward and inverse errors including twists satisfy
// (1+64u)^(l+1)-1 < 65u*(l+1) in these bounds. The inverse componentwise
// bound is on the sum of magnitudes of all its spectral inputs: each
// input reaches each coefficient by one path in the exact butterfly DAG.
// By Parseval and Cauchy–Schwarz, the change in the spectral product's
// 1-norm from forward errors and pointwise rounding is at most
// [2*E+E²+4u*(1+E)²]*N*||a||₂*||b||₂, E=65u*(l+1).
// Adding the inverse and untwist errors and dividing by N is bounded
// above by 512u*(l+2)*||a||₂*||b||₂. The layout checks that this is <1/4
// of a coefficient. All magnitudes here are far below overflow. Allowing
// the absolute subnormal error (at most 2^-1074 per real operation) adds
// far less than u*||a||₂*||b||₂, also covered by that last bound.
pub(super) fn multiply(
    a: &[u64],
    b: &[u64],
    square: bool,
    layout: Layout,
    run: &Run,
) -> Result<Option<Vec<u64>>, Interrupt> {
    run.check()?;
    let Layout { bits, order } = layout;
    let plan = Plan::new(order, run)?;
    let mut x = forward(a, bits, &plan, run)?;
    if square {
        for block in x.chunks_mut(CHECK) {
            run.check()?;
            for z in block {
                *z = C {
                    re: z.re.mul_add(z.re, -(z.im * z.im)),
                    im: 2. * (z.re * z.im),
                };
            }
        }
    } else {
        let y = forward(b, bits, &plan, run)?;
        for (x, y) in x.chunks_mut(CHECK).zip(y.chunks(CHECK)) {
            run.check()?;
            for (a, &b) in x.iter_mut().zip(y) {
                *a = a.mul(b);
            }
        }
    }
    terminal::<true>(&mut x, run)?;
    for roots in plan.stages.iter().rev() {
        stage::<true>(&mut x, roots, run)?;
    }
    let scale = 1. / order as f64;
    // The twist maps x^order to i. After untwisting, the real and
    // imaginary halves are the low and high linear convolution digits.
    let len = a.len() + b.len();
    let mut out = Vec::with_capacity(len);
    let mut pending = 0u128;
    let mut carry = 0i64;
    let mut held = 0;
    let mask = (1 << bits) - 1;
    let pairs = x.iter().zip(&plan.twist);
    let coefficients = pairs
        .clone()
        .map(|(&z, &w)| z.re.mul_add(w.re, z.im * w.im))
        .chain(pairs.map(|(&z, &w)| z.im.mul_add(w.re, -(z.re * w.im))));
    for (i, v) in coefficients.take((64 * len).div_ceil(bits)).enumerate() {
        if i.is_multiple_of(CHECK) {
            run.check()?;
        }
        let scaled = v * scale;
        let rounded = scaled.round_ties_even();
        if !((scaled - rounded).abs() <= 0.25 && rounded.abs() < (1u64 << 52) as f64) {
            return Ok(None);
        }
        let digit = rounded as i64 + carry;
        pending |= u128::from((digit & mask) as u64) << held;
        carry = digit >> bits;
        held += bits;
        if held >= 64 {
            out.push(pending as u64);
            pending >>= 64;
            held -= 64;
        }
    }
    // Centered digits may have a nonzero high convolution coefficient
    // balanced by a negative carry. We need only the residue modulo
    // 2^(64*len), which uniquely determines a product of these lengths.
    Ok((out.len() == len).then_some(out))
}
