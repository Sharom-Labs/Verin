//! Compile the pinned OSR rules and shallow indexes at build time. A first
//! simplify call (possibly with a deadline) must not parse the pack or
//! allocate its index before it can propose a move.

use std::fmt::Write;
use std::path::PathBuf;

use verin_osr::{Domain, Rule, RuleSet, Term, data};

const HEADS: [&str; 8] = [
    "Add", "Multiply", "Power", "Sin", "Cos", "Tan", "Log", "Exp",
];
// Shape names used to emit indexes into the Rust initializer.
const SHAPES: &[&str] = &[
    "Other",
    "Add",
    "Multiply",
    "Power",
    "Sin",
    "Cos",
    "Tan",
    "Log",
    "Exp",
    "Magnitude",
    "MinusOne",
    "Zero",
    "One",
    "Two",
    "Half",
];

#[derive(Debug)]
enum Pattern {
    Slot(usize),
    Integer(i64),
    Half,
    Call(&'static str, Vec<Pattern>),
    Arctan(Box<Pattern>),
}

fn compile(term: &Term, variables: &[String]) -> Pattern {
    use Pattern::*;
    match term {
        Term::Integer(value) => Integer(*value),
        Term::Variable(name) => Slot(
            variables
                .iter()
                .position(|v| v == name)
                .filter(|&i| i < 3)
                .expect("at most three bound variables"),
        ),
        Term::Apply(symbol, args) => {
            let mut args: Vec<_> = args.iter().map(|arg| compile(arg, variables)).collect();
            let head = match (symbol.cd.as_str(), symbol.name.as_str(), args.len()) {
                ("arith1", "plus", 2) => "Add",
                ("arith1", "times", 2) => "Multiply",
                ("arith1", "power", 2) => "Power",
                ("arith1", "abs", 1) => "Magnitude",
                ("arith1", "minus", 2) => {
                    let rhs = args.pop().unwrap();
                    args.push(Call("Multiply", vec![Integer(-1), rhs]));
                    "Add"
                }
                ("arith1", "divide", 2) => {
                    let rhs = args.pop().unwrap();
                    args.push(Call("Power", vec![rhs, Integer(-1)]));
                    "Multiply"
                }
                ("arith1", "root", 2) if matches!(args[1], Integer(2)) => {
                    args[1] = Half;
                    "Power"
                }
                ("transc1", "sin", 1) => "Sin",
                ("transc1", "cos", 1) => "Cos",
                ("transc1", "tan", 1) => "Tan",
                ("transc1", "ln", 1) => "Log",
                ("transc1", "exp", 1) => "Exp",
                ("transc1", "arctan", 1) => return Arctan(Box::new(args.pop().unwrap())),
                _ => panic!("unsupported OSR symbol {symbol}"),
            };
            Call(head, args)
        }
        _ => panic!("unsupported OSR term {term:?}"),
    }
}

impl Pattern {
    fn shape(&self) -> Option<&'static str> {
        Some(match self {
            Self::Slot(_) => return None,
            Self::Integer(-1) => "MinusOne",
            Self::Integer(0) => "Zero",
            Self::Integer(1) => "One",
            Self::Integer(2) => "Two",
            Self::Integer(_) | Self::Arctan(_) => "Other",
            Self::Half => "Half",
            Self::Call(head, _) => head,
        })
    }

    fn emit(&self, out: &mut String) {
        match self {
            Self::Call(head, args) => {
                write!(out, "Pattern::Call(B::{head}, &[").unwrap();
                for arg in args {
                    arg.emit(out);
                    out.push(',');
                }
                out.push_str("])");
            }
            Self::Arctan(arg) => {
                out.push_str("Pattern::Arctan(&");
                arg.emit(out);
                out.push(')');
            }
            _ => write!(out, "Pattern::{self:?}").unwrap(),
        }
    }
}

fn emit_condition(out: &mut String, rule: &Rule, term: &Term) {
    let Term::Apply(relation, args) = term else {
        panic!("OSR condition must be an application")
    };
    let [left, right] = args.as_slice() else {
        panic!("OSR condition must be binary")
    };
    let test = match (relation.cd.as_str(), relation.name.as_str(), right) {
        ("set1", "in", Term::Symbol(set)) if set.is("setname1", "Z") => "Integer",
        ("relation1", "neq", Term::Integer(0)) => "Nonzero",
        ("relation1", "gt", Term::Integer(0)) => "Positive",
        ("relation1", "geq", Term::Integer(0)) => "Nonnegative",
        _ => panic!("unsupported OSR condition {term:?}"),
    };
    let Pattern::Slot(i) = compile(left, &rule.variables) else {
        panic!("expected a condition on a bound variable")
    };
    write!(out, "({i}, Test::{test}),").unwrap();
}

#[derive(Default)]
struct Bucket<'a> {
    rules: Vec<(&'a Rule, Pattern)>,
    first: [u32; SHAPES.len()],
    second: [u32; SHAPES.len()],
    unary: u32,
    binary: u32,
    commutative: u32,
}

impl<'a> Bucket<'a> {
    fn add(&mut self, rule: &'a Rule, pattern: Pattern) {
        let Pattern::Call(head, args) = &pattern else {
            unreachable!()
        };
        let bit = 1_u32
            .checked_shl(self.rules.len() as u32)
            .expect("small pinned rule bucket");
        let mut mark = |a: Option<&str>, b: Option<&str>| {
            for (i, &shape) in SHAPES.iter().enumerate() {
                if a.is_none_or(|a| a == shape) {
                    self.first[i] |= bit;
                }
                if b.is_none_or(|b| b == shape) {
                    self.second[i] |= bit;
                }
            }
        };
        match args.as_slice() {
            [a] => {
                mark(a.shape(), None);
                self.unary |= bit;
            }
            [a, b] => {
                mark(a.shape(), b.shape());
                if matches!(*head, "Add" | "Multiply") {
                    self.commutative |= bit;
                }
                self.binary |= bit;
            }
            _ => unreachable!("indexed unary or binary OSR rule"),
        }
        self.rules.push((rule, pattern));
    }

    fn emit(&self, out: &mut String) {
        write!(
            out,
            "Bucket {{ unary: {}, binary: {}, commutative: {}, rules: &[",
            self.unary, self.binary, self.commutative
        )
        .unwrap();
        for (rule, pattern) in &self.rules {
            assert!(rule.independent.is_empty());
            let cited = |domain| {
                rule.record(domain).filter(|r| r.certified).map(|r| {
                    r.theorem
                        .as_deref()
                        .expect("certified record has a theorem")
                })
            };
            let real = cited(Domain::Real);
            let complex = cited(Domain::Complex);
            assert!(real.is_some() || complex.is_some());
            write!(
                out,
                "Move {{ real: {real:?}, complex: {complex:?}, integer_powers: {}, pattern: ",
                rule.id.starts_with("algebra.power.")
            )
            .unwrap();
            pattern.emit(out);
            out.push_str(", replacement: ");
            compile(&rule.replacement, &rule.variables).emit(out);
            out.push_str(", conditions: &[");
            for term in &rule.conditions {
                emit_condition(out, rule, term);
            }
            out.push_str("] },\n");
        }
        out.push(']');
        for (field, masks) in [("first", &self.first), ("second", &self.second)] {
            write!(out, ", {field}: {{ let mut masks = [0; Shape::COUNT];").unwrap();
            for (&shape, &mask) in SHAPES.iter().zip(masks) {
                if mask != 0 {
                    write!(out, " masks[Shape::{shape} as usize] = {mask};").unwrap();
                }
            }
            // Use the same block for an empty or a populated bucket.
            if masks.iter().all(|&mask| mask == 0) {
                out.push_str(" masks[0] = 0;");
            }
            out.push_str(" masks }");
        }
        out.push_str(" },\n");
    }
}

fn emit_pack(out: &mut String, name: &str, set: &RuleSet) {
    let mut buckets: [_; HEADS.len()] = std::array::from_fn(|_| Bucket::default());
    for rule in &set.rules {
        let pattern = compile(&rule.pattern, &rule.variables);
        let Pattern::Call(head, _) = pattern else {
            unreachable!("indexed OSR head")
        };
        buckets[HEADS
            .iter()
            .position(|h| *h == head)
            .expect("indexed OSR head")]
        .add(rule, pattern);
    }
    writeln!(out, "static {name}: [Bucket; {}] = [", HEADS.len()).unwrap();
    for bucket in &buckets {
        bucket.emit(out);
    }
    out.push_str("];\n");
}

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    for family in ["trigonometry", "algebra"] {
        println!("cargo:rerun-if-changed=../osr/data/{family}/{family}.osr.txt");
    }
    let mut out = String::new();
    // Key the root table by the same shape names, too.
    out.push_str("fn slot(head: FunctionId) -> Option<usize> { match Shape::call(head) {\n");
    for (i, head) in HEADS.iter().enumerate() {
        writeln!(out, "Shape::{head} => Some({i}),").unwrap();
    }
    out.push_str("_ => None, } }\n");
    emit_pack(&mut out, "TRIG", data::trigonometry());
    emit_pack(&mut out, "ALGEBRA", data::algebra());
    let dest = PathBuf::from(std::env::var_os("OUT_DIR").unwrap()).join("osr.rs");
    std::fs::write(dest, out).unwrap();
}
