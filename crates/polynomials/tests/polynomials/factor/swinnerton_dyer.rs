use crate::support::{polynomial, run};
use verin_arithmetic::Integer;
use verin_polynomials::{IntegerPolynomial, IrreducibilityEvidence};

// Minimal polynomials of sums of square roots of the first k primes.
// The Galois group has exponent two, so no single good prime proves
// irreducibility: modular factors have degree at most two.
const TWO: &[i64] = &[1, 0, -10, 0, 1];
const FOUR: &[i64] = &[
    46225, 0, -5596840, 0, 13950764, 0, -7453176, 0, 1513334, 0, -141912, 0, 6476, 0, -136, 0, 1,
];
const FIVE: &[i64] = &[
    2000989041197056,
    0,
    -44660812492570624,
    0,
    183876928237731840,
    0,
    -255690851718529024,
    0,
    172580952324702208,
    0,
    -65892492886671360,
    0,
    15459151516270592,
    0,
    -2349014746136576,
    0,
    239210760462336,
    0,
    -16665641517056,
    0,
    801918722048,
    0,
    -26625650688,
    0,
    602397952,
    0,
    -9028096,
    0,
    84864,
    0,
    -448,
    0,
    1,
];

#[test]
#[ignore = "slow: exhaustive recombination of many quadratic modular factors"]
fn irreducible_despite_splitting_at_every_prime() {
    let run = run();
    for coefficients in [TWO, FOUR, FIVE] {
        let input = polynomial(coefficients);
        let result = input.factor(&run).unwrap();
        assert!(result.check(&input, &run).unwrap());
        assert_eq!(result.factors, vec![(input, 1)]);
        assert!(matches!(
            result.evidence.as_slice(),
            [IrreducibilityEvidence::Recombination { .. }]
        ));
    }
}

#[test]
#[ignore = "slow: recombine multiple leaves on both sides of a split"]
fn product_of_two_multiquadratic_fields() {
    let run = run();
    let left = polynomial(TWO);
    let right = polynomial(&[576, 0, -960, 0, 352, 0, -40, 0, 1]);
    let input = left.multiply(&right, &run).unwrap();
    let result = input.factor(&run).unwrap();
    assert_eq!(result.factors, vec![(left, 1), (right, 1)]);
    assert!(result.check(&input, &run).unwrap());
}

// Even coefficients of the minimal polynomial for the first six primes.
const SIX_EVEN: &[&str] = &[
    "198828783273803025550632280753863681",
    "-8316202966928528723117528333532208416",
    "100392008259975194458539996111340080624",
    "-511762449216265420619809586571618679392",
    "1258829468814790188483900997578812102776",
    "-1771080720430629161685158978892152599456",
    "1585722240968892813653220405983168716752",
    "-968316307427310602872375357706532108000",
    "423140580409718469187953106123559340828",
    "-137048942135190916858196960829292680864",
    "33785494292069713784801456649105169648",
    "-6471399892949448329687739464771529952",
    "978878175154164215599705915851796296",
    "-118444912349891951852181962142375200",
    "11582497564629879101390954172990800",
    "-922739669127277027441017551584608",
    "60261059130667890854325275719238",
    "-3240853899326109989616514647392",
    "143976257181996292530653998416",
    "-5292590468585153795497272608",
    "161038437520893531719546696",
    "-4051269676739248306877664",
    "84041236543621002233072",
    "-1431186296399427673760",
    "19875965471079809820",
    "-223010452468129504",
    "1995413247403984",
    "-13981172308896",
    "74737287288",
    "-293134944",
    "792048",
    "-1312",
    "1",
];

#[test]
#[ignore = "slow: degree-64 irreducibility despite many modular factors"]
fn degree_sixty_four_completes_within_budget() {
    use std::time::Duration;
    use verin_execution::{CancelToken, Clock, EngineMemory, Limits, Run};

    let parse_run = run();
    let input = IntegerPolynomial::new(
        SIX_EVEN
            .iter()
            .flat_map(|&c| {
                [
                    Integer::parse_decimal(c, &parse_run).unwrap(),
                    Integer::ZERO,
                ]
            })
            .collect(),
    );
    let run = Run::new(
        Limits {
            time_limit: Some(Duration::from_secs(4)),
            ..Limits::default()
        },
        Clock::system(),
        CancelToken::new(),
        EngineMemory::new(),
        1,
    );
    let result = input.factor(&run).unwrap();
    assert_eq!(result.content, Integer::ONE);
    assert_eq!(result.factors, vec![(input, 1)]);
}

#[test]
#[ignore = "slow: split and certify a nonmonic product with many modular factors"]
fn finds_exact_split_despite_many_modular_factors() {
    let run = run();
    let left = polynomial(&[3, -2]);
    let normalized_left = polynomial(&[-3, 2]);
    let right = polynomial(FIVE);
    let input = left.multiply(&right, &run).unwrap();
    let result = input.factor(&run).unwrap();
    assert!(result.check(&input, &run).unwrap());
    assert_eq!(result.factors, vec![(normalized_left, 1), (right, 1)]);
}
