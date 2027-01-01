//! Bases stored from SymPy's `test_groebnertools.py` and `test_polytools.py`
//! (SymPy 1.14, BSD licensed), with the generators renamed `x, y, z, w`.

use verin_polynomials::{
    Monomial, MonomialOrder, MultivariateIntegerPolynomial, MultivariateRationalPolynomial,
    PolynomialError,
};
use verin_test_support::start;

use super::{parse, parse_all, to_rational};
use crate::support::{expired_run, integer, modulus, run};

const LEX: MonomialOrder = MonomialOrder::Lexicographic;
const GRADED: MonomialOrder = MonomialOrder::GradedLexicographic;
const REVERSE: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

fn basis(
    order: MonomialOrder,
    count: usize,
    inputs: &[&str],
) -> Vec<MultivariateIntegerPolynomial> {
    MultivariateIntegerPolynomial::groebner_basis(&parse_all(order, count, inputs), &run()).unwrap()
}

const KATSURA_3: [&str; 3] = [
    "x + 2*y + 2*z - 1",
    "x^2 + 2*y^2 + 2*z^2 - x",
    "2*x*y + 2*y*z - y",
];

#[test]
fn katsura_3_lexicographic() {
    let _guard = start();
    assert_eq!(
        basis(LEX, 3, &KATSURA_3),
        parse_all(
            LEX,
            3,
            &[
                "7*x + 8*z + 158*z^2 - 420*z^3 - 7",
                "7*y + 3*z - 79*z^2 + 210*z^3",
                "84*z^4 - 40*z^3 + z^2 + z",
            ]
        )
    );
}

#[test]
fn katsura_3_graded_lexicographic() {
    let _guard = start();
    // SymPy lists the same elements with other signs and order.
    assert_eq!(
        basis(GRADED, 3, &KATSURA_3),
        parse_all(
            GRADED,
            3,
            &[
                "210*z^3 - 79*z^2 + 7*y + 3*z",
                "5*y^2 - 3*z^2 - y + z",
                "10*y*z + 12*z^2 - y - 4*z",
                "x + 2*y + 2*z - 1",
            ]
        )
    );
}

#[test]
fn cyclic_4_lexicographic() {
    let _guard = start();
    let inputs = [
        "x + y + z + w",
        "x*y + x*w + y*z + y*w",
        "x*y*z + x*y*w + x*z*w + y*z*w",
        "x*y*z*w - 1",
    ];
    assert_eq!(
        basis(LEX, 4, &inputs),
        parse_all(
            LEX,
            4,
            &[
                "4*x + 3*w^9 - 4*w^5 - 3*w",
                "4*y + 4*z - 3*w^9 + 4*w^5 + 7*w",
                "4*z^2 + 3*w^10 - 4*w^6 - 3*w^2",
                "4*z*w^4 + 4*z - w^9 + 4*w^5 + 5*w",
                "w^12 - w^8 - w^4 + 1",
            ]
        )
    );
}

#[test]
#[ignore = "slow: about 1.5 ms in a debug build"]
fn minimal_polynomial_over_the_rationals_is_monic() {
    let inputs: Vec<MultivariateRationalPolynomial> = parse_all(
        LEX,
        3,
        &["x^3 + x + 1", "y^2 + y + 1", "x*z + y*z - x^2 - y"],
    )
    .iter()
    .map(to_rational)
    .collect();
    let result = MultivariateRationalPolynomial::groebner_basis(&inputs, &run()).unwrap();
    // SymPy: x + 155/2067 z^5 - ..., y + 4/53 z^5 - ..., z^6 - 7 z^5 + ...
    let expected_integer = parse_all(
        LEX,
        3,
        &[
            "2067*x + 155*z^5 - 1065*z^4 + 6062*z^3 - 11061*z^2 + 6878*z - 975",
            "159*y + 12*z^5 - 91*z^4 + 523*z^3 - 1161*z^2 + 1043*z - 308",
            "z^6 - 7*z^5 + 41*z^4 - 82*z^3 + 89*z^2 - 46*z + 13",
        ],
    );
    assert_eq!(result.len(), 3);
    for (actual, expected) in result.iter().zip(&expected_integer) {
        let leading = expected.terms()[0].1.clone();
        let scale =
            verin_arithmetic::Rational::new(verin_arithmetic::Integer::ONE, leading, &run())
                .unwrap();
        let monic = to_rational(expected)
            .multiply_by_term(&verin_polynomials::Monomial::one(3), &scale, &run())
            .unwrap();
        assert_eq!(actual, &monic);
    }
}

#[test]
fn trivial_ideals() {
    let _guard = start();
    assert!(
        MultivariateIntegerPolynomial::groebner_basis(&[], &run())
            .unwrap()
            .is_empty()
    );
    let zero = MultivariateIntegerPolynomial::zero(2, LEX);
    assert!(
        MultivariateIntegerPolynomial::groebner_basis(&[zero], &run())
            .unwrap()
            .is_empty()
    );
    // x*y - 1 and y: 1 = y*x - (x*y - 1).
    assert_eq!(
        basis(REVERSE, 2, &["x*y - 1", "y"]),
        parse_all(REVERSE, 2, &["1"])
    );
    assert_eq!(
        basis(LEX, 2, &["-6*x^2 + 4*y"]),
        parse_all(LEX, 2, &["3*x^2 - 2*y"])
    );
}

#[test]
fn modulo_a_prime() {
    let _guard = start();
    let inputs = parse_all(LEX, 2, &["x^2 + 1", "x + 1"]);
    // Over the rationals x = -1 is no root of x^2 + 1; modulo 2 it is.
    assert_eq!(
        MultivariateIntegerPolynomial::groebner_basis(&inputs, &run()).unwrap(),
        parse_all(LEX, 2, &["1"])
    );
    assert_eq!(
        MultivariateIntegerPolynomial::groebner_basis_modulo(&inputs, modulus(2), &run()).unwrap(),
        parse_all(LEX, 2, &["x + 1"])
    );
    let inputs = parse_all(LEX, 2, &["3*x*y - 1", "y^2 - 2"]);
    assert_eq!(
        MultivariateIntegerPolynomial::groebner_basis_modulo(&inputs, modulus(7), &run()).unwrap(),
        // y^2 = 2 and 3xy = 1, so 6x = 3xy^2 = y and x = 6y = -y.
        parse_all(LEX, 2, &["x + y", "y^2 + 5"])
    );
}

#[test]
fn different_rings_and_interruption() {
    let _guard = start();
    let a = parse(LEX, 2, "x + y");
    let b = parse(REVERSE, 2, "x - y");
    assert_eq!(
        MultivariateIntegerPolynomial::groebner_basis(&[a.clone(), b], &run()),
        Err(PolynomialError::DifferentRings)
    );
    let inputs = parse_all(LEX, 3, &KATSURA_3);
    assert!(matches!(
        MultivariateIntegerPolynomial::groebner_basis(&inputs, &expired_run()),
        Err(PolynomialError::Interrupted(_))
    ));
}

#[test]
fn cyclic_4_graded_lexicographic() {
    let _guard = start();
    let inputs = [
        "x + y + z + w",
        "x*y + x*w + y*z + y*w",
        "x*y*z + x*y*w + x*z*w + y*z*w",
        "x*y*z*w - 1",
    ];
    assert_eq!(
        basis(GRADED, 4, &inputs),
        parse_all(
            GRADED,
            4,
            &[
                "3*y*z - z^2 + w^6 - 3*w^2",
                "y - 3*z^2*w^3 + z + w^5 + 4*w",
                "y - 3*z*w^4 - 2*z - 2*w^5 - 2*w",
                "z^4 + 2*z^2*w^2 - w^4 - 2",
                "z^3*w + z*w^3 + w^4 + 1",
                "y*z^2 - z^3 - z^2*w - 2*z*w^2 - w^3",
                "y^2 - z^2",
                "y*w + z^2 + z*w + w^2",
                "x + y + z + w",
            ]
        )
        .into_iter()
        .map(|p| positive(&p))
        .collect::<Vec<_>>()
    );
}

/// `p` or `-p`, whichever has a positive leading coefficient.
fn positive(p: &MultivariateIntegerPolynomial) -> MultivariateIntegerPolynomial {
    if p.terms()[0].1.is_negative() {
        p.negate()
    } else {
        p.clone()
    }
}

const KATSURA_4: [&str; 4] = [
    "x + 2*y + 2*z + 2*w - 1",
    "x^2 + 2*y^2 + 2*z^2 + 2*w^2 - x",
    "2*x*y + 2*y*z + 2*z*w - y",
    "y^2 + 2*x*z + 2*y*w - z",
];

#[test]
#[ignore = "slow: about 2 ms in a debug build"]
fn katsura_4_lexicographic() {
    assert_eq!(
        basis(LEX, 4, &KATSURA_4),
        parse_all(
            LEX,
            4,
            &[
                "5913075*x - 159690237696*w^7 + 31246269696*w^6 + 27439610544*w^5 - 6475723368*w^4 - 838935856*w^3 + 275119624*w^2 + 4884038*w - 5913075",
                "1971025*y - 97197721632*w^7 + 73975630752*w^6 - 12121915032*w^5 - 2760941496*w^4 + 814792828*w^3 - 1678512*w^2 - 9158924*w",
                "5913075*z + 371438283744*w^7 - 237550027104*w^6 + 22645939824*w^5 + 11520686172*w^4 - 2024910556*w^3 - 132524276*w^2 + 30947828*w",
                "128304*w^8 - 93312*w^7 + 15552*w^6 + 3144*w^5 - 1120*w^4 + 36*w^3 + 15*w^2 - w",
            ]
        )
    );
}

#[test]
#[ignore = "slow: exact lexicographic basis of 32- to 128-dimensional quotients"]
fn katsura_wide_lexicographic_basis_agrees_with_independent_field_reductions() {
    for degree in [5, 6, 7] {
        check_katsura_lex_against_field_reductions(degree);
    }
}

fn check_katsura_lex_against_field_reductions(degree: usize) {
    use verin_polynomials::Monomial;

    let term = |variables: &[usize], coefficient| {
        let mut powers = vec![0; degree + 1];
        for &i in variables {
            powers[i] += 1;
        }
        (Monomial::new(powers), crate::support::integer(coefficient))
    };
    let linear = std::iter::once(term(&[], -1))
        .chain((0..=degree).map(|i| term(&[i], if i == 0 { 1 } else { 2 })))
        .collect();
    let inputs: Vec<_> = std::iter::once(linear)
        .chain((0..degree as isize).map(|m| {
            (-(degree as isize)..=degree as isize)
                .filter(|&i| (m - i).unsigned_abs() <= degree)
                .map(|i| term(&[i.unsigned_abs(), (m - i).unsigned_abs()], 1))
                .chain(std::iter::once(term(&[m as usize], -1)))
                .collect()
        }))
        .map(|terms| MultivariateIntegerPolynomial::new(degree + 1, LEX, terms).unwrap())
        .collect();
    let run = run();
    let exact = MultivariateIntegerPolynomial::groebner_basis(
        &inputs,
        &run.within(std::time::Duration::from_secs(30)),
    )
    .unwrap();
    if degree == 6 {
        use verin_execution::{CancelToken, Clock, EngineMemory, Limits, Run};
        let serial = Run::new(
            Limits::default(),
            Clock::system(),
            CancelToken::new(),
            EngineMemory::new(),
            1,
        );
        assert_eq!(
            exact,
            MultivariateIntegerPolynomial::groebner_basis(&inputs, &serial).unwrap(),
        );
    }
    assert_eq!(exact.len(), degree + 1);
    assert_eq!(
        exact.last().unwrap().leading_term().unwrap().0.exponents()[degree],
        1 << degree
    );
    let graded: Vec<_> = inputs.iter().map(|poly| poly.with_order(REVERSE)).collect();
    for p in [1_000_000_007, 2_147_483_647] {
        let prime = modulus(p);
        let reference =
            MultivariateIntegerPolynomial::groebner_basis_modulo(&graded, prime, &run).unwrap();
        if degree == 5 {
            // The independently computed graded basis and the result in
            // lex order must generate the same ideal at each good prime.
            for poly in &exact {
                assert!(
                    poly.with_order(REVERSE)
                        .reduce_modulo(&reference, prime, &run)
                        .unwrap()
                        .1
                        .is_zero()
                );
            }
        } else {
            // Inclusion (below) and equality of the finite quotient
            // dimensions imply equality of ideals. Counting the graded
            // staircase avoids reducing a high power in graded order.
            let leaders: Vec<_> = reference
                .iter()
                .map(|p| &p.leading_term().unwrap().0)
                .collect();
            let lex_leaders: Vec<_> = exact
                .iter()
                .enumerate()
                .map(|(i, p)| {
                    let (m, c) = p.leading_term().unwrap();
                    assert_ne!(verin_number_theory::remainder_u64(c, prime.value()), 0);
                    // Pairwise coprime leaders certify that these rows form
                    // a Gröbner basis over the comparison field.
                    assert!(m.exponents().iter().enumerate().all(|(j, &a)| {
                        a == if i != j {
                            0
                        } else if i < degree {
                            1
                        } else {
                            1 << degree
                        }
                    }));
                    m
                })
                .collect();
            for leaders in [leaders, lex_leaders] {
                let zero = vec![0; degree + 1];
                let mut visited = std::collections::BTreeSet::from([zero.clone()]);
                let mut pending = vec![zero];
                while let Some(row) = pending.pop() {
                    for i in 0..row.len() {
                        let mut next = row.clone();
                        next[i] += 1;
                        let standard = leaders
                            .iter()
                            .all(|m| m.exponents().iter().zip(&next).any(|(a, b)| a > b));
                        if standard && visited.insert(next.clone()) {
                            pending.push(next);
                            assert!(visited.len() <= 1 << degree);
                        }
                    }
                }
                assert_eq!(visited.len(), 1 << degree);
            }
        }
        for poly in &inputs {
            assert!(poly.reduce_modulo(&exact, prime, &run).unwrap().1.is_zero());
        }
    }
}

#[test]
#[ignore = "slow: about 2 ms in a debug build"]
fn katsura_4_graded_lexicographic() {
    let expected = parse_all(
        GRADED,
        4,
        &[
            "393*y - 4662*z^2 + 4462*z*w - 59*z + 224532*w^4 - 91224*w^3 - 678*w^2 + 2046*w",
            "-y + 196*z^3 - 21*z^2 + 60*z*w - 18*z - 168*w^3 + 83*w^2 - 9*w",
            "-6*y + 1134*z^2*w - 189*z^2 - 466*z*w + 32*z - 630*w^3 + 57*w^2 + 51*w",
            "33*y + 63*z^2 + 2268*z*w^2 - 188*z*w + 34*z + 2520*w^3 - 849*w^2 + 3*w",
            "7*y^2 - y - 7*z^2 - 24*z*w + 3*z - 15*w^2 + 5*w",
            "14*y*z - y + 14*z^2 + 18*z*w - 4*z + 6*w^2 - 2*w",
            "14*y*w - y + 7*z^2 + 32*z*w - 4*z + 27*w^2 - 9*w",
            "x + 2*y + 2*z + 2*w - 1",
        ],
    );
    assert_eq!(
        basis(GRADED, 4, &KATSURA_4),
        expected.iter().map(positive).collect::<Vec<_>>()
    );
}

#[test]
#[ignore = "slow: tens of milliseconds in a debug build"]
fn czichowski_both_orders() {
    let inputs = [
        "9*x^8 + 36*x^7 - 32*x^6 - 252*x^5 - 78*x^4 + 468*x^3 + 288*x^2 - 108*x + 9",
        "-72*x^7 - 72*y*x^7 - 256*x^6 - 252*y*x^6 + 192*x^5 + 192*y*x^5 + 1280*x^4 + 1260*y*x^4 + 312*x^3 + 312*y*x^3 - 404*y*x^2 - 576*x - 576*y*x + 96 + 108*y",
    ];
    assert_eq!(
        basis(LEX, 2, &inputs),
        parse_all(
            LEX,
            2,
            &[
                "3725588592068034903797967297424801242396746870413359539263038139343329273586196480000*x - 160420835591776763325581422211936558925462474417709511019228211783493866564923546661604487873*y^7 - 1406108495478033395547109582678806497509499966197028487131115097902188374051595011248311352864*y^6 - 5241326875850889518164640374668786338033653548841427557880599579174438246266263602956254030352*y^5 - 10758917262823299139373269714910672770004760114329943852726887632013485035262879510837043892416*y^4 - 13119383576444715672578819534846747735372132018341964647712009275306635391456880068261130581248*y^3 - 9491412317016197146080450036267011389660653495578680036574753839055748080962214787557853941760*y^2 - 3767520915562795326943800040277726397326609797172964377014046018280260848046603967211258368000*y - 632314652371226552085897259159210286886724229880266931574701654721512325555116066073245696000",
                "610733380717522355121*y^8 + 6243748742141230639968*y^7 + 27761407182086143225024*y^6 + 70066148869420956398592*y^5 + 109701225644313784229376*y^4 + 109009005495588442152960*y^3 + 67072101084384786432000*y^2 + 23339979742629593088000*y + 3513592776846090240000",
            ]
        )
    );
    let graded = basis(GRADED, 2, &inputs);
    let expected = parse_all(
        GRADED,
        2,
        &[
            "16996618586000601590732959134095643086442*y^3*x - 32936701459297092865176560282688198064839*y^3 + 78592411049800639484139414821529525782364*y^2*x - 120753953358671750165454009478961405619916*y^2 + 120988399875140799712152158915653654637280*y*x - 144576390266626470824138354942076045758736*y + 60017634054270480831259316163620768960*x^2 + 61976058033571109604821862786675242894400*x - 56266268491293858791834120380427754600960",
            "576689018321912327136790519059646508441672750656050290242749*y^4 + 2326673103677477425562248201573604572527893938459296513327336*y^3 + 110743790416688497407826310048520299245819959064297990236000*y^2*x + 3308669114229100853338245486174247752683277925010505284338016*y^2 + 323150205645687941261103426627818874426097912639158572428800*y*x + 1914335199925152083917206349978534224695445819017286960055680*y + 861662882561803377986838989464278045397192862768588480000*x^2 + 235296483281783440197069672204341465480107019878814196672000*x + 361850798943225141738895123621685122544503614946436727532800",
            "-117584925286448670474763406733005510014188341867*y^3 + 68566565876066068463853874568722190223721653044*y^2*x - 435970731348366266878180788833437896139920683940*y^2 + 196297602447033751918195568051376792491869233408*y*x - 525011527660010557871349062870980202067479780112*y + 517905853447200553360289634770487684447317120*x^3 + 569119014870778921949288951688799397569321920*x^2 + 138877356748142786670127389526667463202210102080*x - 205109210539096046121625447192779783475018619520",
            "-3725142681462373002731339445216700112264527*y^3 + 583711207282060457652784180668273817487940*y^2*x - 12381382393074485225164741437227437062814908*y^2 + 151081054097783125250959636747516827435040*y*x^2 + 1814103857455163948531448580501928933873280*y*x - 13353115629395094645843682074271212731433648*y + 236415091385250007660606958022544983766080*x^2 + 1390443278862804663728298060085399578417600*x - 4716885828494075789338754454248931750698880",
        ],
    );
    // SymPy lists these in another order: compare as sets.
    assert_eq!(graded.len(), expected.len());
    for element in &expected {
        assert!(graded.contains(&positive(element)), "missing {element:?}");
    }
}

#[test]
fn lexicographic_basis_preserves_nonmonic_relations_in_a_large_quotient() {
    let _guard = start();
    let inputs = ["2*x - w^2", "3*y - x^2", "5*z - y^2", "z^4 + z^3 + 7"];
    // Substituting each linear relation in turn gives z = w^8 / 720.
    let expected = parse_all(
        LEX,
        4,
        &[
            "2*x - w^2",
            "12*y - w^4",
            "720*z - w^8",
            "w^32 + 720*w^24 + 1881169920000",
        ],
    );
    assert_eq!(basis(LEX, 4, &inputs), expected);
}

#[test]
fn lexicographic_basis_need_not_be_in_shape_position() {
    let _guard = start();
    let inputs = [
        "x^2 + y^2 - 3",
        "x^2 + 2*y^2 - 5",
        "z^2 + w^2 - 8",
        "z^2 + 2*w^2 - 13",
    ];
    assert_eq!(
        basis(LEX, 4, &inputs),
        parse_all(LEX, 4, &["x^2 - 1", "y^2 - 2", "z^2 - 3", "w^2 - 5"]),
    );
}

#[test]
fn wide_lexicographic_basis_preserves_multiplicity() {
    let _guard = start();
    // The quotient has dimension 32 and a non-square-free elimination
    // polynomial. Its nilpotents must survive the change of order.
    assert_eq!(
        basis(
            LEX,
            4,
            &[
                "x - w^8", "y - w^9", "z - w^10", "x^4", "y^4", "z^4", "w^32"
            ],
        ),
        parse_all(LEX, 4, &["x - w^8", "y - w^9", "z - w^10", "w^32"]),
    );
}

#[test]
fn mixed_bivariate_constraints_give_the_basis_in_the_requested_order() {
    let _guard = start();
    let inputs = ["x^4 - x - 1", "x^3*y - 1"];
    assert_eq!(
        basis(LEX, 2, &inputs),
        parse_all(
            LEX,
            2,
            &["x - y^3 - 2*y^2 + y - 1", "y^4 + y^3 - 3*y^2 + 3*y - 1"]
        ),
    );
    for order in [GRADED, REVERSE] {
        assert_eq!(
            basis(order, 2, &inputs),
            parse_all(
                order,
                2,
                &[
                    "y^3 + 2*y^2 - x - y + 1",
                    "x^2 + y^2 - 2*x + 3*y - 1",
                    "x*y - x + y"
                ]
            ),
        );
    }
    // Removing the constants yields an entire line, not a finite quotient.
    let inputs = ["x^4", "x^3*y"];
    assert_eq!(basis(LEX, 2, &inputs), parse_all(LEX, 2, &inputs));
}

#[test]
fn graded_basis_preserves_the_ideal_when_a_prime_loses_rank() {
    use crate::support::integer;
    use verin_polynomials::Monomial;

    const WIDTH: usize = 6;
    const PRIME: i64 = 2_147_483_647;
    let unit = |i| {
        let mut powers = vec![0; WIDTH];
        powers[i] = 1;
        Monomial::new(powers)
    };
    let one = Monomial::new(vec![0; WIDTH]);
    // All rows reduce to the same nonzero linear equation modulo PRIME.
    // Over Q, their matrix is PRIME times the identity plus the all-ones
    // matrix, so the prescribed integer point is the unique solution.
    let mut inputs: Vec<_> = (0..WIDTH)
        .map(|i| {
            let mut terms = (0..WIDTH)
                .map(|j| (unit(j), integer(if i == j { PRIME + 1 } else { 1 })))
                .collect::<Vec<_>>();
            terms.push((one.clone(), integer(-21 - PRIME * (i as i64 + 1))));
            MultivariateIntegerPolynomial::new(WIDTH, REVERSE, terms).unwrap()
        })
        .collect();
    // Keep a nonlinear input, without changing the ideal.
    let x = MultivariateIntegerPolynomial::variable(WIDTH, REVERSE, 0).unwrap();
    inputs.push(inputs[0].multiply(&x, &run()).unwrap());
    let expected: Vec<_> = (0..WIDTH)
        .map(|i| {
            MultivariateIntegerPolynomial::new(
                WIDTH,
                REVERSE,
                vec![
                    (unit(i), integer(1)),
                    (one.clone(), integer(-(i as i64 + 1))),
                ],
            )
            .unwrap()
        })
        .collect();
    assert_eq!(
        MultivariateIntegerPolynomial::groebner_basis(&inputs, &run()).unwrap(),
        expected,
    );
}

#[test]
#[ignore = "slow: exact graded basis with substantial intermediate coefficient growth"]
fn cyclic_six_finishes_and_agrees_with_the_prime_field_basis() {
    use std::time::Duration;

    let inputs = cyclic_six(REVERSE);
    let exact = MultivariateIntegerPolynomial::groebner_basis(
        &inputs,
        &run().within(Duration::from_secs(60)),
    )
    .unwrap();
    assert_eq!(exact.len(), 45);
    // Independent field reductions start from the original ideal and from
    // the lifted result. At this good prime their reduced bases must agree.
    let prime = modulus(2_147_483_647);
    let image =
        |polys| MultivariateIntegerPolynomial::groebner_basis_modulo(polys, prime, &run()).unwrap();
    assert_eq!(image(&exact), image(&inputs));
}

fn cyclic_six(order: MonomialOrder) -> Vec<MultivariateIntegerPolynomial> {
    cyclic(6, order)
}

fn cyclic(n: usize, order: MonomialOrder) -> Vec<MultivariateIntegerPolynomial> {
    use verin_polynomials::Monomial;
    (1..=n)
        .map(|degree| {
            let terms = if degree == n {
                vec![
                    (Monomial::new(vec![1; n]), crate::support::integer(1)),
                    (Monomial::new(vec![0; n]), crate::support::integer(-1)),
                ]
            } else {
                (0..n)
                    .map(|start| {
                        let mut powers = vec![0; n];
                        for j in 0..degree {
                            powers[(start + j) % n] = 1;
                        }
                        (Monomial::new(powers), crate::support::integer(1))
                    })
                    .collect()
            };
            MultivariateIntegerPolynomial::new(n, order, terms).unwrap()
        })
        .collect()
}

#[test]
#[ignore = "slow: full cyclic seven basis with one and two certificate workers"]
fn large_graded_basis_does_not_depend_on_worker_count() {
    use verin_execution::{CancelToken, Clock, EngineMemory, Limits, Run};

    let _guard = start();
    let inputs = cyclic(7, REVERSE);
    let basis = |threads| {
        let run = Run::new(
            Limits::default(),
            Clock::system(),
            CancelToken::new(),
            EngineMemory::new(),
            threads,
        );
        MultivariateIntegerPolynomial::groebner_basis(&inputs, &run).unwrap()
    };
    let serial = basis(1);
    assert_eq!(serial.len(), 209);
    assert_eq!(basis(2), serial);
}

#[test]
#[ignore = "slow: exact lexicographic elimination of a six-variable cyclic ideal"]
fn cyclic_six_lexicographic_preserves_the_ideal() {
    let inputs = cyclic_six(LEX);
    let exact = MultivariateIntegerPolynomial::groebner_basis(
        &inputs,
        &run().within(std::time::Duration::from_secs(60)),
    )
    .unwrap();
    assert_eq!(exact.len(), 17);
    assert_same_ideal(&inputs, &exact);
}

#[test]
#[ignore = "slow: lexicographic basis of an 81-dimensional quotient"]
fn shape_basis_beyond_the_exact_conversion_limit_preserves_the_ideal() {
    // Coprime cubic leaders: the inputs are their own graded basis, with
    // 3^4 = 81 standard monomials, above the exact change-of-order limit.
    let inputs = parse_all(
        LEX,
        4,
        &["x^3 - y - 1", "y^3 - z - 2", "z^3 - w - 3", "w^3 + x - 5"],
    );
    let exact = MultivariateIntegerPolynomial::groebner_basis(
        &inputs,
        &run().within(std::time::Duration::from_secs(60)),
    )
    .unwrap();
    assert_eq!(exact.len(), 4);
    let (last, others) = exact.split_last().unwrap();
    assert_eq!(last.leading_term().unwrap().0.exponents(), &[0, 0, 0, 81]);
    for (i, g) in others.iter().enumerate() {
        let mut leader = [0; 4];
        leader[i] = 1;
        assert_eq!(g.leading_term().unwrap().0.exponents(), &leader[..]);
    }
    assert_same_ideal(&inputs, &exact);
}

#[test]
#[ignore = "slow: exact elimination of a polynomial plane curve"]
fn polynomial_graph_lexicographic_elimination_preserves_the_ideal() {
    // Polynomial graphs must return the entire elimination ideal, not just
    // a polynomial vanishing on the curve. Include generators with signed,
    // nonunit coefficients, which produce cancellations in their powers.
    for generators in [
        ["x^6+x-y", "x^5+x^2-z"],
        ["x^12+x-y", "x^11+x^2-z"],
        ["2*x^10-x-y", "x^9+3*x^2-z"],
    ] {
        let inputs = parse_all(LEX, 3, &generators);
        let exact = MultivariateIntegerPolynomial::groebner_basis(
            &inputs,
            &run().within(std::time::Duration::from_secs(10)),
        )
        .unwrap();
        assert!(
            exact
                .iter()
                .any(|p| p.terms().iter().all(|(m, _)| m.exponents()[0] == 0))
        );
        let run = run().within(std::time::Duration::from_secs(60));
        assert_contained_in_graded_ideal(&inputs, &exact, &run);
        for f in inputs {
            assert!(has_zero_fraction_free_remainder(f, &exact, &run));
        }
    }
}

fn assert_same_ideal(
    inputs: &[MultivariateIntegerPolynomial],
    lex: &[MultivariateIntegerPolynomial],
) {
    let run = run().within(std::time::Duration::from_secs(60));
    assert_contained_in_graded_ideal(inputs, lex, &run);
    let lex: Vec<_> = lex.iter().map(to_rational).collect();
    for f in inputs {
        let (_, remainder) = to_rational(f).reduce(&lex, &run).unwrap();
        assert!(remainder.is_zero());
    }
}

/// Reduce by an independently computed graded basis of the original ideal.
fn assert_contained_in_graded_ideal(
    inputs: &[MultivariateIntegerPolynomial],
    lex: &[MultivariateIntegerPolynomial],
    run: &verin_execution::Run,
) {
    let graded_inputs: Vec<_> = inputs.iter().map(|f| f.with_order(REVERSE)).collect();
    let graded = MultivariateIntegerPolynomial::groebner_basis(&graded_inputs, run).unwrap();
    let graded: Vec<_> = graded.iter().map(to_rational).collect();
    for f in lex {
        let (_, remainder) = to_rational(&f.with_order(REVERSE))
            .divide_by_list(&graded, run)
            .unwrap();
        assert!(remainder.is_zero());
    }
}

/// Cancel entire integer rows up to nonzero scalar multiples. This gives
/// the same zero test over Q without normalizing a fraction at every term.
fn has_zero_fraction_free_remainder(
    mut f: MultivariateIntegerPolynomial,
    basis: &[MultivariateIntegerPolynomial],
    run: &verin_execution::Run,
) -> bool {
    use verin_arithmetic::Integer;
    use verin_polynomials::Monomial;

    let one = Monomial::new(vec![0; f.variable_count()]);
    let mut steps = 0usize;
    while let Some((m, c)) = f.terms().first() {
        let Some((g, power, scale)) = basis
            .iter()
            .filter_map(|g| {
                let (lm, lc) = g.terms().first()?;
                Some((g, m.divide(lm)?, lc))
            })
            .min_by_key(|(g, _, lc)| (lc.bit_length(), g.terms().len()))
        else {
            return false;
        };
        let common = c.gcd(scale, run).unwrap();
        let left = scale.divide_floor(&common, run).unwrap().0;
        let right = c.divide_floor(&common, run).unwrap().0;
        f = f
            .multiply_by_term(&one, &left, run)
            .unwrap()
            .subtract(&g.multiply_by_term(&power, &right, run).unwrap())
            .unwrap();
        steps += 1;
        if steps.is_multiple_of(8) && !f.is_zero() {
            let mut content = Integer::ZERO;
            for (_, c) in f.terms() {
                content = content.gcd(c, run).unwrap();
                if content == Integer::ONE {
                    break;
                }
            }
            if content != Integer::ONE {
                f = MultivariateIntegerPolynomial::new(
                    f.variable_count(),
                    f.order(),
                    f.terms()
                        .iter()
                        .map(|(m, c)| (m.clone(), c.divide_floor(&content, run).unwrap().0))
                        .collect(),
                )
                .unwrap();
            }
        }
    }
    true
}

/// `x² - 1` for the first variables, `x - 1` for the others.
fn nine_variables(squares: usize) {
    let _guard = start();
    let inputs: Vec<_> = (0..9)
        .map(|variable| {
            let one = Monomial::one(9);
            let degree = if variable < squares { 2 } else { 1 };
            let power = one.with_exponent(variable, degree);
            let terms = vec![(power, integer(1)), (one, integer(-1))];
            MultivariateIntegerPolynomial::new(9, LEX, terms).unwrap()
        })
        .collect();
    assert_eq!(
        MultivariateIntegerPolynomial::groebner_basis(&inputs, &run()).unwrap(),
        inputs
    );
}

#[test]
fn nine_variables_with_pure_powers() {
    nine_variables(5);
}

#[test]
#[ignore = "slow: a 512-dimensional quotient"]
fn nine_variables_with_squares() {
    nine_variables(9);
}

/// One call for each power ran out of stack.
#[test]
#[ignore = "slow: a 130-dimensional quotient; smaller ones are converted another way"]
fn redundant_high_power_in_shape_position() {
    let _guard = start();
    // z^65 = 16 follows from the other generators, hence the last one.
    let inputs = [
        "w^2 - x",
        "x^2 - y",
        "y^2 - z",
        "x*z^16 - 2",
        "z^65000 - 2^4000",
    ];
    assert_eq!(
        basis(LEX, 4, &inputs),
        parse_all(LEX, 4, &["x - w^2", "y - w^4", "z - w^8", "w^130 - 2"])
    );
}
