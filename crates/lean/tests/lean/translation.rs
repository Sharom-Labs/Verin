//! Generative printer round trips. Lean elaborates the printed syntax and
//! checks definitional equality against an independently constructed term.
//! A mere parser success would miss changed precedence or captured names.

use verin_lean::translation::{
    Arithmetic, Ast, Atom, Connective, Domain, Function, Items, Sort, print,
};
use verin_lean::{LeanClaim, Verdict, check};

fn resolve(id: usize) -> Result<Atom, std::convert::Infallible> {
    Ok(match id {
        0 => Atom::Name("n".into()),
        1 => Atom::Name("α'".into()),
        2 => Atom::Integer("-3".into()),
        _ => Atom::Rational("-2".into(), "5".into()),
    })
}

fn item(ast: Ast) -> Items<Ast> {
    Items::One(Box::new(ast))
}

fn pair(left: Items<Ast>, right: Items<Ast>) -> Items<Ast> {
    Items::Pair(Box::new(left), Box::new(right))
}

// Reproducible bounded exploration with independently generated fully
// applied reference terms (no precedence or name selection shared with print).
fn term(seed: u64, depth: u8) -> (Ast, String) {
    if depth == 0 {
        return match seed % 4 {
            0 => (Ast::Variable(0), "n".into()),
            1 => (
                Ast::Cast(Box::new(Ast::Variable(1))),
                "Complex.ofReal α'".into(),
            ),
            2 => (Ast::Literal(2, Sort::Complex), "(-3 : ℂ)".into()),
            _ => (
                Ast::Literal(3, Sort::Complex),
                "HDiv.hDiv (-2 : ℂ) (5 : ℂ)".into(),
            ),
        };
    }
    let (a, x) = term(
        seed.rotate_left(17).wrapping_mul(0x9e3779b97f4a7c15),
        depth - 1,
    );
    let (b, y) = term(
        seed.rotate_right(13).wrapping_add(0x517cc1b727220a95),
        depth - 1,
    );
    match seed % 7 {
        0 => (
            Ast::Power(Box::new(a), Box::new(b)),
            format!("HPow.hPow ({x}) ({y})"),
        ),
        1 => (
            Ast::Apply(Function::Sin, Sort::Complex, Box::new(a)),
            format!("Complex.sin ({x})"),
        ),
        2 => (
            Ast::Cast(Box::new(Ast::Apply(
                Function::Exp,
                Sort::Real,
                Box::new(Ast::Variable(1)),
            ))),
            "Complex.ofReal (Real.exp α')".into(),
        ),
        3 => (
            Ast::Arithmetic(Arithmetic::Product, Sort::Complex, pair(item(a), item(b))),
            format!("HMul.hMul ({x}) ({y})"),
        ),
        4 => (
            Ast::Apply(Function::Magnitude, Sort::Complex, Box::new(a)),
            format!("Complex.ofReal (norm ({x}))"),
        ),
        5 => (
            Ast::Apply(Function::Log, Sort::Complex, Box::new(a)),
            format!("Complex.log ({x})"),
        ),
        _ => (
            Ast::Arithmetic(
                Arithmetic::Sum,
                Sort::Complex,
                pair(item(a), pair(item(b), item(Ast::Variable(0)))),
            ),
            format!("HAdd.hAdd (HAdd.hAdd ({x}) ({y})) n"),
        ),
    }
}

fn claim(statement: String, tactic: &str) -> LeanClaim {
    LeanClaim {
        imports: vec![
            "Verin.Rules.Simplification".into(),
            "Verin.Rules.Domains".into(),
        ],
        statement: format!("(n : ℂ) (α' : ℝ) : {statement}"),
        proof: format!("  {tactic}\n"),
    }
}

#[test]
#[ignore = "slow: parses generated ASTs with Lean"]
fn printed_ast_round_trips_through_lean() {
    let project = super::project();
    let mut claims = Vec::new();
    for i in 0_u64..52 {
        let (ast, expected) = term(i.wrapping_mul(0x5851f42d4c957f2d), (i % 4) as u8);
        let printed = print(&ast, &mut resolve).unwrap();
        claims.push(claim(format!("{printed} = ({expected} : ℂ)"), "rfl"));
        let obligation = Ast::Connect(
            Connective::And,
            pair(
                item(Ast::Member(Box::new(Ast::Variable(0)), Domain::Naturals)),
                item(Ast::Not(Box::new(Ast::PowerDefined(
                    Box::new(ast),
                    Box::new(Ast::Variable(0)),
                )))),
            ),
        );
        let printed = print(&obligation, &mut resolve).unwrap();
        claims.push(claim(format!("{printed} ↔ And (∃ k : ℕ, n = (k : ℂ)) (Not (Verin.Rules.PowerDefined ({expected}) n))"), "rfl"));
    }
    let results = check(&project, &claims, None).unwrap();
    for (claim, verdict) in claims.iter().zip(results.verdicts) {
        assert_eq!(verdict, Verdict::Accepted, "{}", claim.statement);
    }
}

#[test]
fn a_sign_hint_alone_cannot_replace_a_principal_logarithm() {
    use verin_lean::translation::{Expr, Kind, translate};
    let test = verin_test_support::start();
    // The binder is real but has no sign hypothesis. At -1 the two logs
    // differ by iπ; an erroneous sign hint cannot justify the replacement.
    let x = Expr {
        kind: Kind::Variable(1, Sort::Real),
        nonnegative: true,
    };
    let log = Expr {
        kind: Kind::Apply(Function::Log, Box::new(x)),
        nonnegative: false,
    };
    let result = translate(&log, &Items::Empty).unwrap();
    assert!(matches!(
        result.value,
        Ast::Apply(Function::Log, Sort::Complex, _)
    ));
    test.finish();
}
