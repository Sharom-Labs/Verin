//! Retired instructions for the public integer kernels at fixed limb widths.
//! Build this example twice, with and without `--features verin/gmp`,
//! keeping both executables. Operand generation and checks are not timed.

use std::fmt::Write;
use std::hint::black_box;

use verin::{Integer, Run};
use verin_test_counters::process_counters;

fn operand(limbs: usize, mut seed: u64) -> Integer {
    Integer::from_sign_and_limbs(
        false,
        (0..limbs)
            .map(|_| {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                seed | (1 << 63)
            })
            .collect(),
    )
}

fn main() {
    let mut args: Vec<_> = std::env::args().skip(1).collect();
    let hex = args.last().is_some_and(|arg| arg == "--hex");
    if hex {
        args.pop();
    }
    let [operation, left, right] = &args[..] else {
        panic!(
            "usage: integer_kernels multiply|square|wide-multiply|wide-square|divide|wide-divide LEFT_LIMBS RIGHT_LIMBS [--hex]"
        );
    };
    let a: usize = left.parse().unwrap();
    let b: usize = right.parse().unwrap();
    let limit = if hex { 131_072 } else { 8192 };
    assert!((1..=limit).contains(&a) && (1..=limit).contains(&b));
    verin_test_counters::load_executable_pages();
    let x = operand(a, 42);
    let y = operand(b, 55);
    let run = Run::unlimited();
    let operate = || match operation.as_str() {
        "multiply" => (x.multiply(&y, &run).unwrap(), Integer::ZERO),
        "square" => (x.multiply(&x, &run).unwrap(), Integer::ZERO),
        "wide-multiply" => (x.multiply_wide(&y, &run).unwrap(), Integer::ZERO),
        "wide-square" => (x.multiply_wide(&x, &run).unwrap(), Integer::ZERO),
        "divide" => x.divide_floor(&y, &run).unwrap(),
        "wide-divide" => x.divide_floor_wide(&y, &run).unwrap(),
        _ => panic!("unknown kernel"),
    };
    let expected = operate();
    let minimum = if a.max(b) > 8192 { 3 } else { 24 };
    let repetitions = (2_000_000 / a.saturating_mul(b)).clamp(minimum, 4000);
    let mut samples = Vec::new();
    for _ in 0..7 {
        let before = process_counters()
            .instructions
            .expect("instruction counter");
        for _ in 0..repetitions {
            black_box(operate());
        }
        let after = process_counters()
            .instructions
            .expect("instruction counter");
        samples.push((after - before) / repetitions as u64);
    }
    let text = |value: &Integer| {
        if !hex {
            return value.to_string();
        }
        let limbs = value.magnitude_limbs();
        let Some((&high, rest)) = limbs.split_last() else {
            return "0".to_string();
        };
        let mut result = String::with_capacity(16 * limbs.len() + 1);
        if value.is_negative() {
            result.push('-');
        }
        write!(result, "{high:x}").unwrap();
        for limb in rest.iter().rev() {
            write!(result, "{limb:016x}").unwrap();
        }
        result
    };
    println!(
        "{}",
        serde_json::json!({
            "operation": operation, "left": a, "right": b,
            "gmp_product": Integer::prefers_native_product(a.min(b), a.max(b), &run),
            "samples": samples, "quotient_or_product": text(&expected.0),
            "remainder": text(&expected.1),
        })
    );
}
