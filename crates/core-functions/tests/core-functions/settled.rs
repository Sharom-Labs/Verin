//! Adding terms to a settled sum takes a shortcut (`add_to_settled`): it
//! must give exactly what the full rule gives on all the terms, with the
//! same guards and the same recorded steps. Each case builds the same
//! values in two workspaces: one adds the terms to the settled sum `s`
//! (the shortcut), the other passes `s`'s terms themselves (the full rule).

use super::*;
use std::sync::Mutex;

struct Generator(u64);
impl Generator {
    fn next(&mut self, bound: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((self.0 >> 33) % bound as u64) as usize
    }
}

/// A term as data, so both workspaces build the same one.
#[derive(Clone, Debug)]
struct Recipe {
    /// `numerator / denominator`, or ±2^9999 (sums of two overflow the
    /// coefficient budget) when `big`.
    numerator: i64,
    denominator: i64,
    big: bool,
    /// Indices into `vocabulary`.
    factors: Vec<usize>,
    /// Attach the guard `z ≠ 0`.
    guarded: bool,
}

/// Factors whose collection behaves differently: plain symbols, a pole
/// (erasing it keeps `x ≠ 0`), an unknown power of a possibly zero base
/// (erasing it is vetoed, so cancelling terms stay), a power that facts
/// prove nonzero (erased without a guard), and a held term (never joins).
fn vocabulary(ctx: &Ctx<'_>) -> Result<Vec<Expr>, Error> {
    let (x, y, z) = (symbol(ctx, "x"), symbol(ctx, "y"), symbol(ctx, "z"));
    Ok(vec![
        x,
        y,
        z,
        ctx.power(x, integer(ctx, -1))?,
        ctx.power(x, y)?,
        ctx.power(integer(ctx, 2), y)?,
        ctx.power(x, integer(ctx, 2))?,
        ctx.construct_builtin(BuiltinFunction::Hold, &[z])?,
        ctx.power(y, integer(ctx, -1))?,
    ])
}

fn random_recipe(generator: &mut Generator) -> Recipe {
    // The held factor is not a scalar, and a sum with one is never taken
    // apart this way: keep it rare.
    let factors = (0..generator.next(3))
        .map(|_| match generator.next(9) {
            7 if generator.next(8) != 0 => generator.next(7),
            index => index,
        })
        .collect::<Vec<_>>();
    Recipe {
        numerator: generator.next(9) as i64 - 4,
        denominator: generator.next(3) as i64 + 1,
        big: generator.next(12) == 0,
        factors,
        guarded: generator.next(16) == 0,
    }
}

/// A case: the settled sum's terms, the added terms, and where the sum
/// goes among them.
#[derive(Debug)]
struct Case {
    sum: Vec<Recipe>,
    added: Vec<Recipe>,
    at: usize,
    recording: bool,
}

fn random_case(generator: &mut Generator) -> Case {
    let sum: Vec<Recipe> = (0..8 + generator.next(16))
        .map(|_| random_recipe(generator))
        .collect();
    let added = (0..1 + generator.next(4))
        .map(|_| {
            if generator.next(3) == 0 {
                return random_recipe(generator);
            }
            // Joins a term of the sum: cancels it, adds to it, or repeats it.
            let mut recipe = sum[generator.next(sum.len())].clone();
            match generator.next(3) {
                0 => recipe.numerator = -recipe.numerator,
                1 => recipe.numerator = generator.next(5) as i64 - 2,
                _ => {}
            }
            recipe.guarded = generator.next(8) == 0;
            recipe
        })
        .collect::<Vec<_>>();
    Case {
        at: generator.next(added.len() + 1),
        recording: generator.next(2) == 0,
        sum,
        added,
    }
}

fn build(ctx: &Ctx<'_>, vocabulary: &[Expr], recipe: &Recipe) -> Result<Expr, Error> {
    let coefficient = if recipe.big {
        let big = Integer::from_i64(2).power(9999, ctx.run())?;
        ctx.integer(if recipe.numerator < 0 {
            big.negate()
        } else {
            big
        })?
    } else {
        fraction(ctx, recipe.numerator, recipe.denominator)
    };
    let mut factors = vec![coefficient];
    factors.extend(recipe.factors.iter().map(|&index| vocabulary[index]));
    let term = ctx.construct_builtin(BuiltinFunction::Multiply, &factors)?;
    if !recipe.guarded {
        return Ok(term);
    }
    let z = symbol(ctx, "z");
    let condition = ctx.construct_builtin(BuiltinFunction::NotEqual, &[z, integer(ctx, 0)])?;
    ctx.guarded(term, &[condition])
}

/// Collects recorded construction steps.
#[derive(Default)]
struct Steps(Mutex<Vec<ConstructionStep>>);

impl Recorder for Steps {
    fn record(&self, _step: Step) {}

    fn record_construction(&self, step: &ConstructionRecord<'_>) {
        self.0.lock().unwrap().push(step.to_step());
    }
}

/// A recorded step in workspace-independent terms: the function, the
/// arguments (omitted for the case's own construction, given differently
/// on purpose), the output, the conditions, and the theorems.
type Summary = (
    FunctionId,
    Option<Vec<u128>>,
    u128,
    Vec<u128>,
    Vec<RuleTheorem>,
);

/// What one workspace computes: whether the sum was a long sum of
/// scalars (so the shortcut applied), and the result's content hash and recorded steps,
/// or the error.
type Outcome = (bool, Result<(u128, Vec<Summary>), String>);

fn run_case(registry: &Arc<Registry>, case: &Case, shortcut: bool) -> Outcome {
    let workspace = Workspace::new(registry.clone());
    let settings = Arc::new(Settings {
        recording: case.recording,
        ..Settings::default()
    });
    workspace.run(settings, &Run::unlimited(), |ctx| {
        let vocabulary = vocabulary(ctx).unwrap();
        let build_all = |recipes: &[Recipe]| -> Result<Vec<Expr>, Error> {
            recipes
                .iter()
                .map(|recipe| build(ctx, &vocabulary, recipe))
                .collect()
        };
        let (sum, added) = match (build_all(&case.sum), build_all(&case.added)) {
            (Ok(sum), Ok(added)) => (sum, added),
            (Err(error), _) | (_, Err(error)) => return (false, Err(error.to_string())),
        };
        let sum = match ctx.construct_builtin(BuiltinFunction::Add, &sum) {
            Ok(sum) => sum,
            Err(error) => return (false, Err(error.to_string())),
        };
        let (terms, conditions) = match ctx.view(sum).unwrap() {
            NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
            _ => (sum, Vec::new()),
        };
        let terms = match ctx.view(terms).unwrap() {
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Add.id() => arguments.to_vec(),
            _ => vec![terms],
        };
        // The shortcut applies to long sums of scalars.
        let scalar = |e: &Expr| ctx.facts(*e).unwrap().bits.contains(FactBits::SCALAR);
        let long = terms.len() >= 8 && terms.iter().chain(&added).all(scalar);
        let mut arguments = added.clone();
        if shortcut {
            arguments.insert(case.at, sum);
        } else {
            // The same gathered arguments: the sum's terms in its place,
            // and its guards on a zero, which gathering drops.
            arguments.splice(case.at..case.at, terms);
            if !conditions.is_empty() {
                arguments.push(ctx.guarded(integer(ctx, 0), &conditions).unwrap());
            }
        }
        let steps = Arc::new(Steps::default());
        let result = ctx.with_recorder(steps.clone(), |ctx| {
            ctx.construct_builtin(BuiltinFunction::Add, &arguments)
        });
        // Steps record the arguments with guards stripped.
        let given: Vec<Expr> = arguments
            .iter()
            .map(|&argument| match ctx.view(argument).unwrap() {
                NodeView::Guarded { value, .. } => value,
                _ => argument,
            })
            .collect();
        let hashes = |items: &[Expr]| -> Vec<u128> {
            items.iter().map(|&item| ctx.content_hash(item)).collect()
        };
        let summaries = steps
            .0
            .lock()
            .unwrap()
            .iter()
            .map(|step| {
                let own = step.function == BuiltinFunction::Add.id() && step.arguments == given;
                (
                    step.function,
                    (!own).then(|| hashes(&step.arguments)),
                    ctx.content_hash(step.output),
                    hashes(&step.conditions),
                    step.theorems.clone(),
                )
            })
            .collect();
        (
            long,
            result
                .map(|result| (ctx.content_hash(result), summaries))
                .map_err(|error| error.to_string()),
        )
    })
}

fn registry() -> Arc<Registry> {
    let mut builder = RegistryBuilder::new();
    verin_core_functions::register(&mut builder).unwrap();
    Arc::new(builder.finish(&[]).unwrap())
}

fn sweep(seed: u64, cases: usize) {
    let registry = registry();
    let mut generator = Generator(seed);
    let mut long = 0;
    for _ in 0..cases {
        let case = random_case(&mut generator);
        let (was_long, shortcut) = run_case(&registry, &case, true);
        let (_, full) = run_case(&registry, &case, false);
        assert_eq!(shortcut, full, "{case:#?}");
        long += usize::from(was_long);
    }
    // Most cases must exercise the shortcut, or the sweep proves nothing.
    assert!(2 * long > cases, "only {long} of {cases} sums were long");
}

fn term(numerator: i64, factors: &[usize]) -> Recipe {
    Recipe {
        numerator,
        denominator: 1,
        big: false,
        factors: factors.to_vec(),
        guarded: false,
    }
}

fn big(negative: bool, factors: &[usize]) -> Recipe {
    Recipe {
        numerator: if negative { -1 } else { 1 },
        big: true,
        ..term(1, factors)
    }
}

/// Eight scalar terms that join nothing, so that the sum is long.
fn with_filler(terms: &[Recipe]) -> Vec<Recipe> {
    let pairs = [
        [2, 2],
        [1, 4],
        [2, 5],
        [0, 6],
        [2, 8],
        [1, 2],
        [0, 1],
        [1, 1],
    ];
    let filler = pairs.iter().map(|pair| term(1, pair));
    terms.iter().cloned().chain(filler).collect()
}

fn check(case: Case) {
    let registry = registry();
    let (long, shortcut) = run_case(&registry, &case, true);
    assert!(long);
    assert_eq!(shortcut, run_case(&registry, &case, false).1, "{case:#?}");
}

#[test]
fn cancelling_a_pole_in_a_settled_sum_keeps_its_guard() {
    let _test = verin_test_support::start();
    // Numbers add too, and a guarded term joins.
    let guarded = Recipe {
        guarded: true,
        ..term(3, &[1])
    };
    check(Case {
        sum: with_filler(&[term(2, &[3]), term(5, &[]), term(1, &[1])]),
        added: vec![term(-2, &[3]), term(-5, &[]), guarded],
        at: 1,
        recording: true,
    });
}

#[test]
fn a_kept_group_in_a_settled_sum_collects_once_joined() {
    let _test = verin_test_support::start();
    // Cancelling terms with an unknown power of a possibly zero base stay
    // (erasing them is vetoed), until a third term joins them.
    check(Case {
        sum: with_filler(&[term(1, &[4, 2]), term(-1, &[4, 2])]),
        added: vec![term(1, &[4, 2])],
        at: 0,
        recording: true,
    });
}

#[test]
fn coefficients_join_a_settled_sum_in_argument_order() {
    let _test = verin_test_support::start();
    // 2^9999 + 2^9999 overflows before -2^9999 could bring the sum back.
    check(Case {
        sum: with_filler(&[big(false, &[0]), big(false, &[0])]),
        added: vec![big(true, &[0])],
        at: 1,
        recording: false,
    });
}

#[test]
#[ignore = "slow: seeded property sweep"]
fn adding_to_a_settled_sum_matches_the_full_rule() {
    sweep(0xceda_5e77, 5000);
}

/// A conjunction is read left to right, so its parts keep the order given,
/// also when another is added to a long stated one.
#[test]
fn the_parts_of_a_stated_conjunction_keep_their_order_when_it_is_extended() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let zero = integer(ctx, 0);
        let mut parts: Vec<Expr> = (0..10)
            .map(|k| {
                let x = symbol(ctx, &format!("x{k}"));
                ctx.construct_builtin(BuiltinFunction::NotEqual, &[x, zero])
            })
            .collect::<Result<_, Error>>()?;
        let in_order = ctx.construct_builtin(BuiltinFunction::And, &parts)?;
        parts[..9].reverse();
        let stated = ctx.claim_call(BuiltinFunction::And, &parts[..9])?;
        let extended = ctx.construct_builtin(BuiltinFunction::And, &[stated, parts[9]])?;
        assert_eq!(
            extended,
            ctx.construct_builtin(BuiltinFunction::And, &parts)?
        );
        assert_ne!(extended, in_order);
        Ok(())
    });
}
