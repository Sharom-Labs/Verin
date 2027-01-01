use crate::support::{integer, polynomial, run};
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
    assert_irreducible_within_budget(SIX_EVEN);
}

#[test]
#[ignore = "slow: degree-128 irreducibility despite many modular factors"]
fn degree_one_hundred_twenty_eight_completes_within_budget() {
    assert_irreducible_within_budget(SEVEN_EVEN);
}

#[test]
#[ignore = "slow: certify a degree-256 polynomial that splits at every good prime"]
fn degree_two_hundred_fifty_six_completes_within_budget() {
    let coefficients: Vec<_> = include_str!("swinnerton_dyer_eight.txt").lines().collect();
    assert_irreducible_within_budget(&coefficients);
}

fn four_second_run() -> verin_execution::Run {
    use std::time::Duration;
    use verin_execution::{CancelToken, Clock, EngineMemory, Limits, Run};

    Run::new(
        Limits {
            time_limit: Some(Duration::from_secs(4)),
            ..Limits::default()
        },
        Clock::system(),
        CancelToken::new(),
        EngineMemory::new(),
        1,
    )
}

fn assert_irreducible_within_budget(coefficients: &[&str]) {
    let input = from_even_coefficients(coefficients);
    let run = four_second_run();
    let result = input.factor(&run).unwrap();
    assert!(result.check(&input, &run).unwrap());
    assert_eq!(result.content, Integer::ONE);
    assert_eq!(result.factors, vec![(input, 1)]);
}

fn from_even_coefficients(coefficients: &[&str]) -> IntegerPolynomial {
    let parse_run = run();
    IntegerPolynomial::new(
        coefficients
            .iter()
            .flat_map(|&c| {
                [
                    Integer::parse_decimal(c, &parse_run).unwrap(),
                    Integer::ZERO,
                ]
            })
            .collect(),
    )
}

#[test]
#[ignore = "slow: recombine distinct factors with many modular leaves"]
fn translates_of_multiquadratic_irreducibles_factor_exactly() {
    let run = run();
    let left = from_even_coefficients(SIX_EVEN);
    // Translation preserves irreducibility but removes the even-power
    // structure used by the cheaper quadratic-composition check.
    let step = polynomial(&[1, 1]);
    let right = left.coefficients().iter().rev().fold(
        IntegerPolynomial::constant(Integer::ZERO),
        |value, c| {
            value
                .multiply(&step, &run)
                .unwrap()
                .add(&IntegerPolynomial::constant(c.clone()))
        },
    );
    let expected = [(right, 1), (left, 1)];
    let input = super::reference_product(Integer::ONE, &expected);
    let run = four_second_run();
    let result = input.factor(&run).unwrap();
    assert!(result.check(&input, &run).unwrap());
    assert_eq!(result.content, Integer::ONE);
    assert_eq!(result.factors, expected);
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

const SEVEN_EVEN: &[&str] = &[
    "6104549033356152351183622743336946156997116945571290671544232012635281247174656",
    "-1979332218966262763404623423933399216372970816025375863206386201041334973549772800",
    "114443186458102017092614835398864206088793349459276761475370522232714155835900559360",
    "-2087575691209236858435792217764374972813046075089780265983260917463325994284979585024",
    "16716250476390977580950080425030616631242279069796556057134933814043328606210711617536",
    "-76431585652014306418790100466495642786362055976712829993797418545032395556080029007872",
    "227510504918546958442694560500124432204989575703102547969432519195254842814782056169472",
    "-475264198475130011327972808006230361670490710409645801780428907455183907133730565652480",
    "731321656041136502813325320880423834610439782762544652956373864706564730461129103376384",
    "-857834471403601877816627441633642526746656338035964968069692458744011458425706833248256",
    "787265909309000387335881380051652216976719850221121335543831090127895235509330034819072",
    "-577162615893024502436193627071730991090649826233885934937087410682120934716479274745856",
    "343886600266789637669174020274889859253852583037587384336984884212255119842232795922432",
    "-168968896094951871220592251783876197627153489712136554975555379398006690399860463501312",
    "69328286222792763936166428809935435016283234718829593678305416286739172459771252965376",
    "-24012423936843422983664419034967658392253041339773750729314743871217266876690278121472",
    "7087400216301248406935638938338547806673540992218610748799100702008031297565435625472",
    "-1797440944170890279779100736006313773174949684282278977921510597025191732858423607296",
    "394541795322651690997364472125919980119682030107254869225384173116410204836228759552",
    "-75436261236812253890297534029787599571028589753948108400750537219252833234098061312",
    "12634818624198462792789349509296643132469708514509611868902735369579621920802865152",
    "-1863073542983433867881229581621476255629304337666733964550453617405955291639447552",
    "242933099192153062379085564296090175169797231896499051247394875826047104038469632",
    "-28121980260113441327370606480010293698530108057910207055174671125351645283614720",
    "2900167276164727484488369575698467570641163199184050244519498579487876477616128",
    "-267278245823376341039030848791200840505989009415084332736718941531253629779968",
    "22072993483001442717951150630572556710933713008058963890548257702815956205568",
    "-1637468781492256799257058926891534772153906496815043605613589865518818394112",
    "109353447465990461154275059499930652350787933570216664853116299417183322112",
    "-6586584781044762754432396591638754183394424832456820491052336315709259776",
    "358404476657045798221185207665972092789370888127462103083799647054987264",
    "-17643821163437882868803982766421967698853581671011330793428596771782656",
    "786771463486737904901334422970970984278509597478185633401174342238208",
    "-31811688238714823368149191179217477823106022727607833886872387452928",
    "1167269095437034737064958364676023058927895636364215434384647389184",
    "-38894363335290611786893550060260484541460160774028092162111963136",
    "1177448771461871651202200634331348411268343626505480719944384512",
    "-32394336913641258849353443650851479472030483934129124892737536",
    "810071835349198150995621571598474517830171152379101103259648",
    "-18411255997011296404052320913540805709615470999464193294336",
    "380230601699989780374785617619544696145646704081646911488",
    "-7132301957881064719840880712188705556574633376329236480",
    "121439217109863588265569520357373136629333683844677632",
    "-1875291050929870162366823926401808580653122456649728",
    "26235624898904259344524445640360306520117739520000",
    "-332084478409994215399530611292635780117855993856",
    "3796979926061784897224016596870837336599953408",
    "-39139939226262688074304167944574068714373120",
    "362907500511928056526647383772124600598528",
    "-3018461171642321639305647827126375677952",
    "22448962185771842540598609233462689792",
    "-148724589043422506063449283488645120",
    "873767439111740880059627877695488",
    "-4528074772014246499433674964992",
    "20565944068124191640272240640",
    "-81230636490597428034535424",
    "276356206556779286986752",
    "-800188570767203368960",
    "1941887196244590592",
    "-3870496802398208",
    "6162060360704",
    "-7524792320",
    "6609152",
    "-3712",
    "1",
];

#[test]
#[ignore = "slow: exact recombination with several multiquadratic divisors"]
fn several_irreducible_factors_each_split_modulo_every_good_prime() {
    // The two quartics generate Q(sqrt(2),sqrt(3)) and
    // Q(sqrt(2),sqrt(5)); the degree-32 factor is the minimal polynomial
    // of sqrt(2)+sqrt(3)+sqrt(5)+sqrt(7)+sqrt(11). In each field the
    // independent sign flips give a full orbit and all automorphisms
    // have order at most two. At a good prime, no leaf has degree > 2.
    let factors = [
        (polynomial(TWO), 1),
        (polynomial(&[9, 0, -14, 0, 1]), 1),
        (polynomial(FIVE), 1),
    ];
    super::assert_reference_factorization(integer(1), &factors);
}

#[test]
#[ignore = "slow: recombination with a leading coefficient other than one"]
fn many_modular_factors_with_a_leading_coefficient() {
    // No factor of degree above two at any good prime, so the product of
    // degree 80 has at least forty. The reciprocal of the degree-16
    // polynomial has leading coefficient 46225.
    let run = run();
    let reciprocal = polynomial(&FOUR.iter().rev().copied().collect::<Vec<_>>());
    let five = polynomial(FIVE);
    let next = polynomial(&[1, 1]);
    // Horner's rule for the degree-32 polynomial at x + 1.
    let mut translated = IntegerPolynomial::zero();
    for &coefficient in FIVE.iter().rev() {
        translated = translated
            .multiply(&next, &run)
            .unwrap()
            .add(&polynomial(&[coefficient]));
    }
    let input = reciprocal
        .multiply(&five, &run)
        .unwrap()
        .multiply(&translated, &run)
        .unwrap();
    let result = input.factor(&run).unwrap();
    assert!(result.check(&input, &run).unwrap());
    assert_eq!(result.content, Integer::ONE);
    assert_eq!(result.factors.len(), 3);
    for factor in [reciprocal, five, translated] {
        assert!(result.factors.contains(&(factor, 1)));
    }
}
