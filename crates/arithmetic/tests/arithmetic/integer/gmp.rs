//! Wide arithmetic agrees with the portable path, including signed floor division.

use verin_arithmetic::Integer;

use crate::support::{CASES, Generator, assert_canonical, run, unexpired_run};

#[test]
fn wide_integer_products_and_floor_division_agree_with_the_portable_backend() {
    let native = run();
    // Limited calls use portable arithmetic so that they can sample the
    // clock during computation. This fake clock never advances.
    let portable = unexpired_run();
    let mut rng = Generator::new(0x102f_17ae);
    let boundary = [(127, 192), (128, 191), (128, 192), (137, 258), (132, 136)];
    for case in 0..CASES {
        let (m, n) = boundary.get(case).copied().unwrap_or_else(|| {
            let m = 128 + rng.below(97) as usize;
            (m, m + 64 + rng.below(129) as usize)
        });
        let mut value = |width, negative| {
            let mut words: Vec<_> = (0..width).map(|_| rng.limb()).collect();
            if case % 2 == 0 {
                words[width - 1] |= 1 << 63;
            } else {
                words[width - 1] = 1;
            }
            Integer::from_sign_and_limbs(negative, words)
        };
        let a = value(n, case % 2 == 0);
        let b = value(m, case % 3 == 0);
        let product = a.multiply(&b, &native).unwrap();
        assert_eq!(product, a.multiply(&b, &portable).unwrap());
        assert_canonical(&product);
        for dividend in [&a, &product] {
            let (q, r) = dividend.divide_floor(&b, &native).unwrap();
            assert_eq!(
                (q.clone(), r.clone()),
                dividend.divide_floor(&b, &portable).unwrap()
            );
            assert_eq!(q.multiply(&b, &portable).unwrap().add(&r), *dividend);
            assert!(r.abs() < b.abs());
            assert!(r.is_zero() || r.is_negative() == b.is_negative());
            assert_canonical(&q);
            assert_canonical(&r);
        }
    }
}
