//! Berlekamp elimination over small primes. Use compact pivot rows and
//! defer the preimage calculation until a column actually vanishes. A
//! compile-time modulus enables vectorized scaled row additions.

use verin_execution::{Run, map_in_order};

use crate::{ModularPolynomial, PolynomialError};

struct Pivot {
    row: Vec<u16>,
    centered: Vec<i8>,
    eliminated_by: Vec<u16>,
    inverse: u16,
}
type Basis = Vec<ModularPolynomial>;

pub(super) fn try_basis(
    polynomial: &ModularPolynomial,
    run: &Run,
) -> Result<Option<Basis>, PolynomialError> {
    macro_rules! dispatch {
        ($($p:literal),+) => {
            match polynomial.modulus().value() {
                $($p => basis::<$p>(polynomial, run).map(Some),)+
                _ => Ok(None),
            }
        };
    }
    dispatch!(
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61
    )
}

fn basis<const P: u16>(
    polynomial: &ModularPolynomial,
    run: &Run,
) -> Result<Basis, PolynomialError> {
    let f = polynomial.coefficients();
    let n = f.len() - 1;
    let field = polynomial.modulus();
    let mut image = vec![0; n];
    image[0] = 1;
    let coeff = f[..n].iter().map(|&c| c as u16).collect::<Vec<_>>();
    let advance = (n >= 1024 && (7..=13).contains(&P)).then(|| ImageStep::<P>::new(&coeff));
    let mut row_to_power = vec![0; n];
    let mut pivots: Vec<Option<Pivot>> = (0..n).map(|_| None).collect();
    let mut kernel = vec![ModularPolynomial::constant(field, 1)];
    let parallel = n >= 1536 && run.threads() > 1;
    let mut power = 1;
    while power < n {
        // Above the first missing pivot, the current row basis can reduce
        // a tile of columns without changing. Install any new pivots only
        // after that frozen prefix, in the original column order.
        let stop = if parallel {
            row_to_power
                .iter()
                .rposition(|&p| p == 0)
                .map_or(0, |row| row + 1)
        } else {
            n
        };
        let count = if n - stop >= 256 {
            (n - power).min(64)
        } else {
            1
        };
        let mut next_column = |index: usize| -> Result<Vec<u16>, PolynomialError> {
            run.check()?;
            if let Some(advance) = &advance {
                advance.apply(&mut image);
            } else {
                // Advance x^(p*(i-1)) to x^(p*i), reducing one degree at a time.
                for _ in 0..P {
                    let top = image[n - 1];
                    image.copy_within(..n - 1, 1);
                    image[0] = 0;
                    if top != 0 {
                        accumulate::<P>(&mut image, &coeff, P - top);
                    }
                }
            }

            let mut column = image.clone();
            column[index] = (column[index] + P - 1) % P;
            Ok(column)
        };
        let (single, reduced) = if count > 1 {
            let images = (power..power + count)
                .map(&mut next_column)
                .collect::<Result<Vec<_>, _>>()?;
            let reduced = map_in_order(run, &images, |offset, column| {
                let mut column = column.clone();
                let mut used = vec![0; power + offset];
                let mut deferred = 0;
                reduce_column::<P>(
                    &mut column,
                    &mut used,
                    stop..n,
                    &row_to_power,
                    &pivots,
                    &mut deferred,
                    run,
                )?;
                Ok::<_, PolynomialError>((column, used, deferred))
            })?;
            (None, reduced)
        } else {
            (Some((next_column(power)?, vec![0; power], 0)), Vec::new())
        };
        let start = if count > 1 { stop } else { n };
        for (offset, (mut column, mut used, mut deferred)) in
            single.into_iter().chain(reduced).enumerate()
        {
            let index = power + offset;
            if let Some((row, leading)) = reduce_column::<P>(
                &mut column,
                &mut used,
                0..start,
                &row_to_power,
                &pivots,
                &mut deferred,
                run,
            )? {
                let inverse = field
                    .inverse(u64::from(leading))
                    .ok_or(PolynomialError::NotInvertible)? as u16;
                column.truncate(row);
                if deferred != 0 {
                    normalize::<P>(&mut column);
                }
                scale::<P>(&mut column, inverse);
                row_to_power[row] = index;
                let centered = if P <= 11 && n >= 1024 {
                    column.iter().map(|&x| center::<P>(x)).collect()
                } else {
                    Vec::new()
                };
                pivots[index] = Some(Pivot {
                    row: column,
                    centered,
                    eliminated_by: used,
                    inverse,
                });
            } else {
                let source = preimage::<P>(used, &pivots, run)?;
                kernel.push(ModularPolynomial::new(field, source));
            }
        }
        power += count;
    }
    Ok(kernel)
}

#[inline(never)]
fn reduce_column<const P: u16>(
    column: &mut [u16],
    used: &mut [u16],
    rows: std::ops::Range<usize>,
    row_to_power: &[usize],
    pivots: &[Option<Pivot>],
    deferred: &mut usize,
    run: &Run,
) -> Result<Option<(usize, u16)>, PolynomialError> {
    let stop = rows.start;
    let mut row = rows.end;
    while row > stop {
        row -= 1;
        let leading = if *deferred == 0 {
            column[row]
        } else {
            column[row] % P
        };
        if leading == 0 {
            continue;
        }
        let pivot_power = row_to_power[row];
        if pivot_power != 0 {
            run.check()?;
            if column.len() >= 256 && row - stop >= PANEL - 1 {
                let first = row + 1 - PANEL;
                if let Some((first, panel)) = row
                    .checked_sub(WIDE_PANEL - 1)
                    .filter(|&first| column.len() >= 1024 && first >= stop)
                    .map(|first| (first, &row_to_power[first..first + WIDE_PANEL]))
                    .filter(|(_, panel)| !panel.contains(&0))
                {
                    eliminate_panel::<P, WIDE_PANEL>(
                        column,
                        first,
                        panel.try_into().expect("full panel"),
                        pivots,
                        used,
                    );
                    if P <= 11 {
                        *deferred += 1;
                        // Each centered panel adds a nonnegative value <= 840.
                        // Reduce in bulk before the sum can reach 2^16.
                        if *deferred == 64 {
                            normalize::<P>(&mut column[..first]);
                            *deferred = 0;
                        }
                    }
                    row = first;
                    continue;
                }
                let panel = row_to_power[first..]
                    .first_chunk::<PANEL>()
                    .expect("full pivot panel");
                if !panel.contains(&0) {
                    eliminate_panel::<P, PANEL>(column, first, panel, pivots, used);
                    *deferred = 0;
                    row = first;
                    continue;
                }
            }
            let pivot = pivots[pivot_power].as_ref().expect("recorded pivot");
            used[pivot_power] = leading;
            if row > stop && row_to_power[row - 1] != 0 {
                // Eliminate two consecutive pivot rows in one pass. The
                // top coefficient of the second row depends only on the
                // first elimination, not on the lower part of the column.
                let next = row - 1;
                let next_power = row_to_power[next];
                let second = pivots[next_power].as_ref().expect("recorded pivot");
                let top = (column[next] + (P - leading) * pivot.row[next]) % P;
                used[next_power] = top;
                accumulate_pair::<P>(
                    &mut column[..next],
                    &pivot.row[..next],
                    &second.row,
                    P - leading,
                    P - top,
                );
                row = next;
            } else {
                accumulate::<P>(&mut column[..row], &pivot.row, P - leading);
            }
            *deferred = 0;
        } else {
            return Ok(Some((row, leading)));
        }
    }
    Ok(None)
}

fn preimage<const P: u16>(
    mut used: Vec<u16>,
    pivots: &[Option<Pivot>],
    run: &Run,
) -> Result<Vec<u64>, PolynomialError> {
    let mut end = used.len();
    let mut source = vec![0; end + 1];
    source[end] = 1;
    while end > 1 {
        if used[end - 1] == 0 {
            end -= 1;
            continue;
        }
        run.check()?;
        if let Some(first) = end.checked_sub(PANEL).filter(|&first| first >= 1)
            && pivots[first..end].iter().all(Option::is_some)
        {
            let mut rows = [&[][..]; PANEL];
            let mut factors = [0; PANEL];
            for i in 0..PANEL {
                let j = end - 1 - i;
                let mut top = used[j];
                for k in 0..i {
                    top += factors[k] * rows[k][j];
                }
                let pivot = pivots[j].as_ref().expect("recorded pivot");
                let coefficient = (top % P * pivot.inverse) % P;
                factors[i] = if coefficient == 0 { 0 } else { P - coefficient };
                source[j] = u64::from(factors[i]);
                rows[i] = &pivot.eliminated_by;
            }
            accumulate_panel::<P>(&mut used[..first], rows, factors);
            end = first;
        } else {
            end -= 1;
            let pivot = pivots[end].as_ref().expect("recorded pivot");
            let coefficient = (used[end] * pivot.inverse) % P;
            source[end] = u64::from(P - coefficient);
            accumulate::<P>(&mut used[..end], &pivot.eliminated_by, P - coefficient);
        }
    }
    Ok(source)
}

#[inline(never)]
fn accumulate<const P: u16>(output: &mut [u16], row: &[u16], factor: u16) {
    for (x, &y) in output.iter_mut().zip(row) {
        *x = (*x + factor * y) % P;
    }
}

const PANEL: usize = 8;
const WIDE_PANEL: usize = 16;

/// Multiplication by x^P modulo the monic input. Compute the P quotient
/// coefficients from the top, then apply all shifted divisor rows together.
/// Adjacent row views share a single padded copy of the divisor.
struct ImageStep<const P: u16> {
    padded: Vec<u16>,
    centered: Vec<i8>,
}

impl<const P: u16> ImageStep<P> {
    fn new(coefficients: &[u16]) -> Self {
        let mut padded = vec![0; WIDE_PANEL - 1];
        padded.extend_from_slice(coefficients);
        let centered = if P <= 11 {
            padded.iter().map(|&x| center::<P>(x)).collect()
        } else {
            Vec::new()
        };
        Self { padded, centered }
    }

    fn apply(&self, image: &mut [u16]) {
        let n = image.len();
        let step = usize::from(P);
        let pad = WIDE_PANEL - 1;
        let mut factors = [0; WIDE_PANEL];
        for k in (0..step).rev() {
            let mut top = image[n - step + k];
            for (j, &factor) in factors[..step].iter().enumerate().skip(k + 1) {
                top += factor * self.padded[pad + n + k - j];
            }
            factors[k] = P - top % P;
        }
        image.copy_within(..n - step, step);
        image[..step].fill(0);
        if P <= 11 {
            let rows = std::array::from_fn(|i| &self.centered[pad - i..]);
            accumulate_centered::<P, false>(image, rows, factors.map(|a| center::<P>(a % P)));
        } else {
            let rows = std::array::from_fn(|i| &self.padded[pad - i..]);
            accumulate_wide::<P>(image, rows, factors);
        }
    }
}

/// Solve the small triangular leading block first, then apply its combined
/// update to the rest of the column. This traverses the target only once and
/// reduces once per entry, rather than once for every pivot pair.
fn eliminate_panel<const P: u16, const N: usize>(
    column: &mut [u16],
    first: usize,
    powers: &[usize; N],
    pivots: &[Option<Pivot>],
    used: &mut [u16],
) {
    let mut rows = [&[][..]; N];
    let mut factors = [0; N];
    for (i, &power) in powers.iter().rev().enumerate() {
        let index = first + N - 1 - i;
        let mut top = column[index];
        for j in 0..i {
            top += factors[j] * rows[j][index];
        }
        let top = top % P;
        used[power] = top;
        rows[i] = &pivots[power].as_ref().expect("recorded pivot").row;
        factors[i] = P - top;
    }
    let dst = &mut column[..first];
    if N == PANEL {
        accumulate_panel::<P>(
            dst,
            rows.as_slice().try_into().unwrap(),
            factors.as_slice().try_into().unwrap(),
        );
    } else if P <= 11 {
        let powers: &[usize; WIDE_PANEL] = powers.as_slice().try_into().unwrap();
        let centered = std::array::from_fn(|i| {
            pivots[powers[WIDE_PANEL - 1 - i]]
                .as_ref()
                .expect("recorded pivot")
                .centered
                .as_slice()
        });
        let factors: [i8; WIDE_PANEL] = std::array::from_fn(|i| center::<P>(factors[i] % P));
        accumulate_centered::<P, true>(dst, centered, factors);
    } else {
        accumulate_wide::<P>(
            dst,
            rows.as_slice().try_into().unwrap(),
            factors.as_slice().try_into().unwrap(),
        );
    }
}

// Eight scaled residues plus the original entry fit in u16 for P <= 61.
#[inline(never)]
fn accumulate_panel<const P: u16>(
    output: &mut [u16],
    [r0, r1, r2, r3, r4, r5, r6, r7]: [&[u16]; PANEL],
    [a, b, c, d, e, f, g, h]: [u16; PANEL],
) {
    let n = output.len();
    let r0 = &r0[..n];
    let r1 = &r1[..n];
    let r2 = &r2[..n];
    let r3 = &r3[..n];
    let r4 = &r4[..n];
    let r5 = &r5[..n];
    let r6 = &r6[..n];
    let r7 = &r7[..n];
    for (i, x) in output.iter_mut().enumerate() {
        *x = (*x
            + a * r0[i]
            + b * r1[i]
            + c * r2[i]
            + d * r3[i]
            + e * r4[i]
            + f * r5[i]
            + g * r6[i]
            + h * r7[i])
            % P;
    }
}

// P <= 61; even two unreduced products and the original residue fit in u16.
#[inline(never)]
fn accumulate_pair<const P: u16>(
    output: &mut [u16],
    first: &[u16],
    second: &[u16],
    a: u16,
    b: u16,
) {
    for ((x, &y), &z) in output.iter_mut().zip(first).zip(second) {
        *x = (*x + a * y + b * z) % P;
    }
}

fn normalize<const P: u16>(row: &mut [u16]) {
    for x in row {
        *x %= P;
    }
}

fn scale<const P: u16>(row: &mut [u16], factor: u16) {
    if factor != 1 {
        for x in row {
            *x = (*x * factor) % P;
        }
    }
}

// Sixteen products below 61² fit u16. Keep this loop straight-line so
// the same bounded arithmetic can vectorize on different targets.
#[inline(never)]
fn accumulate_wide<const P: u16>(
    output: &mut [u16],
    rows: [&[u16]; WIDE_PANEL],
    factors: [u16; WIDE_PANEL],
) {
    let n = output.len();
    let [
        r0,
        r1,
        r2,
        r3,
        r4,
        r5,
        r6,
        r7,
        r8,
        r9,
        r10,
        r11,
        r12,
        r13,
        r14,
        r15,
    ] = rows.map(|row| &row[..n]);
    for (i, x) in output.iter_mut().enumerate() {
        *x = (*x
            + factors[0] * r0[i]
            + factors[1] * r1[i]
            + factors[2] * r2[i]
            + factors[3] * r3[i]
            + factors[4] * r4[i]
            + factors[5] * r5[i]
            + factors[6] * r6[i]
            + factors[7] * r7[i]
            + factors[8] * r8[i]
            + factors[9] * r9[i]
            + factors[10] * r10[i]
            + factors[11] * r11[i]
            + factors[12] * r12[i]
            + factors[13] * r13[i]
            + factors[14] * r14[i]
            + factors[15] * r15[i])
            % P;
    }
}

fn center<const P: u16>(value: u16) -> i8 {
    if value > P / 2 {
        value as i8 - P as i8
    } else {
        value as i8
    }
}

// Centered residues at P <= 11 are in [-5, 5]. Four products fit in
// each signed byte; at P <= 5 all sixteen products fit without widening.
// This halves the inner loop's row traffic and doubles the number
// of multiply-accumulate lanes where byte vectors are available.
#[inline(never)]
fn accumulate_centered<const P: u16, const DEFER: bool>(
    output: &mut [u16],
    rows: [&[i8]; WIDE_PANEL],
    [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p]: [i8; WIDE_PANEL],
) {
    let length = output.len();
    let [
        r0,
        r1,
        r2,
        r3,
        r4,
        r5,
        r6,
        r7,
        r8,
        r9,
        r10,
        r11,
        r12,
        r13,
        r14,
        r15,
    ] = rows.map(|row| &row[..length]);
    macro_rules! dot4 {
        ($a:expr, $b:expr, $c:expr, $d:expr) => {
            ($a).wrapping_add($b).wrapping_add($c).wrapping_add($d)
        };
    }
    for (t, x) in output.iter_mut().enumerate() {
        let s0 = dot4!(a * r0[t], b * r1[t], c * r2[t], d * r3[t]);
        let s1 = dot4!(e * r4[t], f * r5[t], g * r6[t], h * r7[t]);
        let s2 = dot4!(i * r8[t], j * r9[t], k * r10[t], l * r11[t]);
        let s3 = dot4!(m * r12[t], n * r13[t], o * r14[t], p * r15[t]);
        let sum = if P <= 5 {
            i16::from(dot4!(s0, s1, s2, s3))
        } else {
            i16::from(s0) + i16::from(s1) + i16::from(s2) + i16::from(s3)
        };
        // Add a multiple of P so the reduction always takes a nonnegative input.
        *x = (*x + 40 * P).wrapping_add_signed(sum);
        if !DEFER {
            *x %= P;
        }
    }
}
