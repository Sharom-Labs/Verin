//! Pure translation. Atom IDs refer to exact literals and scoped symbols in
//! the caller's table; this module neither opens that table nor prints Lean.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sort {
    Real,
    Complex,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arithmetic {
    Sum,
    Product,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Function {
    Sin,
    Cos,
    Sinh,
    Cosh,
    Exp,
    Log,
    Tan,
    Magnitude,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Relation {
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Connective {
    And,
    Or,
    Implies,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Domain {
    Complexes,
    Reals,
    Rationals,
    Integers,
    Naturals,
    PositiveReals,
    NonnegativeReals,
    NegativeReals,
    NonpositiveReals,
}

/// An ordered sequence. Adapters build balanced trees for wide calls.
#[derive(Debug, PartialEq, Eq)]
pub enum Items<T> {
    Empty,
    One(Box<T>),
    Pair(Box<Items<T>>, Box<Items<T>>),
}

#[derive(Debug)]
pub struct Expr {
    pub kind: Kind,
    /// Intrinsic fact, valid wherever the expression is defined. It is
    /// used only to choose Real.log instead of the principal Complex.log.
    pub nonnegative: bool,
}

#[derive(Debug)]
pub enum Kind {
    Literal(usize, bool), // ID and whether the exact number is negative
    Variable(usize, Sort),
    Arithmetic(Arithmetic, Items<Expr>),
    Power(Box<Expr>, Box<Expr>),
    Apply(Function, Box<Expr>),
}

#[derive(Debug)]
pub enum Condition {
    Truth(bool),
    Connect(Connective, Items<Condition>),
    Not(Box<Condition>),
    Compare(Relation, Expr, Expr),
    Member(Expr, Domain),
}

/// Arithmetic and propositional Lean syntax, before names, numerals,
/// precedence or whitespace are printed.
#[derive(Debug, PartialEq, Eq)]
pub enum Ast {
    Literal(usize, Sort),
    Variable(usize),
    Cast(Box<Ast>),
    Arithmetic(Arithmetic, Sort, Items<Ast>),
    Power(Box<Ast>, Box<Ast>),
    Apply(Function, Sort, Box<Ast>),
    Truth(bool),
    Connect(Connective, Items<Ast>),
    Not(Box<Ast>),
    Compare(Relation, Box<Ast>, Box<Ast>),
    Member(Box<Ast>, Domain),
    Nonzero(Box<Ast>),
    PowerDefined(Box<Ast>, Box<Ast>),
}

#[derive(Debug)]
pub struct Translated {
    pub value: Ast,
    /// Explicit guards first, then primitive domains in postorder.
    pub defined: Items<Ast>,
}

pub fn translate(expr: &Expr, guards: &Items<Condition>) -> Option<Translated> {
    match conditions(guards) {
        Some(guards) => Some(Translated {
            value: value(expr, Sort::Complex),
            defined: joined(guards, domains(expr)),
        }),
        None => None,
    }
}

pub fn condition(expr: &Condition) -> Option<Ast> {
    match expr {
        Condition::Truth(truth) => Some(Ast::Truth(*truth)),
        Condition::Connect(op, parts) => match conditions(parts) {
            Some(parts) => Some(Ast::Connect(*op, parts)),
            None => None,
        },
        Condition::Not(inner) => match condition(inner) {
            Some(inner) => Some(Ast::Not(Box::new(inner))),
            None => None,
        },
        Condition::Compare(rel, a, b) => {
            if total(a) && total(b) {
                let sort = match rel {
                    Relation::Equal | Relation::NotEqual => Sort::Complex,
                    _ => {
                        if real(a) && real(b) {
                            Sort::Real
                        } else {
                            Sort::Complex
                        }
                    }
                };
                Some(Ast::Compare(
                    *rel,
                    Box::new(value(a, sort)),
                    Box::new(value(b, sort)),
                ))
            } else {
                None
            }
        }
        Condition::Member(expr, domain) => {
            if total(expr) {
                Some(Ast::Member(Box::new(value(expr, Sort::Complex)), *domain))
            } else {
                None
            }
        }
    }
}

fn conditions(exprs: &Items<Condition>) -> Option<Items<Ast>> {
    match exprs {
        Items::Empty => Some(Items::Empty),
        Items::One(expr) => match condition(expr) {
            Some(ast) => Some(Items::One(Box::new(ast))),
            None => None,
        },
        Items::Pair(left, right) => match conditions(left) {
            Some(left) => match conditions(right) {
                Some(right) => Some(Items::Pair(Box::new(left), Box::new(right))),
                None => None,
            },
            None => None,
        },
    }
}

fn total(expr: &Expr) -> bool {
    matches!(domains(expr), Items::Empty)
}

fn real(expr: &Expr) -> bool {
    match &expr.kind {
        Kind::Literal(..) => true,
        Kind::Variable(_, sort) => matches!(sort, Sort::Real),
        Kind::Arithmetic(_, args) => all_real(args),
        Kind::Power(..) => false,
        Kind::Apply(fun, arg) => real_application(*fun, arg),
    }
}

fn all_real(args: &Items<Expr>) -> bool {
    match args {
        Items::Empty => true,
        Items::One(arg) => real(arg),
        Items::Pair(left, right) => all_real(left) && all_real(right),
    }
}

fn real_application(fun: Function, arg: &Expr) -> bool {
    // Real.log does not agree with Complex.log on negative reals.
    (!matches!(fun, Function::Log) || arg.nonnegative) && real(arg)
}

fn values(args: &Items<Expr>, sort: Sort) -> Items<Ast> {
    match args {
        Items::Empty => Items::Empty,
        Items::One(arg) => Items::One(Box::new(value(arg, sort))),
        Items::Pair(left, right) => {
            Items::Pair(Box::new(values(left, sort)), Box::new(values(right, sort)))
        }
    }
}

fn application(fun: Function, argument: &Expr, sort: Sort) -> Ast {
    match sort {
        Sort::Real => Ast::Apply(fun, Sort::Real, Box::new(value(argument, Sort::Real))),
        Sort::Complex => {
            if real_application(fun, argument) {
                Ast::Cast(Box::new(Ast::Apply(
                    fun,
                    Sort::Real,
                    Box::new(value(argument, Sort::Real)),
                )))
            } else {
                Ast::Apply(fun, Sort::Complex, Box::new(value(argument, Sort::Complex)))
            }
        }
    }
}

fn value(expr: &Expr, sort: Sort) -> Ast {
    match &expr.kind {
        Kind::Literal(id, _) => Ast::Literal(*id, sort),
        Kind::Variable(id, declared) => {
            if matches!(sort, Sort::Complex) && matches!(declared, Sort::Real) {
                Ast::Cast(Box::new(Ast::Variable(*id)))
            } else {
                Ast::Variable(*id)
            }
        }
        Kind::Arithmetic(op, args) => Ast::Arithmetic(*op, sort, values(args, sort)),
        Kind::Power(base, exponent) => Ast::Power(
            Box::new(value(base, Sort::Complex)),
            Box::new(value(exponent, Sort::Complex)),
        ),
        Kind::Apply(fun, argument) => application(*fun, argument, sort),
    }
}

fn joined(left: Items<Ast>, right: Items<Ast>) -> Items<Ast> {
    match (&left, &right) {
        (Items::Empty, _) => right,
        (_, Items::Empty) => left,
        _ => Items::Pair(Box::new(left), Box::new(right)),
    }
}

fn children(args: &Items<Expr>) -> Items<Ast> {
    match args {
        Items::Empty => Items::Empty,
        Items::One(expr) => domains(expr),
        Items::Pair(left, right) => joined(children(left), children(right)),
    }
}

fn domains(expr: &Expr) -> Items<Ast> {
    match &expr.kind {
        Kind::Literal(..) | Kind::Variable(..) => Items::Empty,
        Kind::Arithmetic(_, args) => children(args),
        Kind::Apply(fun, argument) => {
            let here = match fun {
                Function::Log => Items::One(Box::new(Ast::Nonzero(Box::new(value(
                    argument,
                    Sort::Complex,
                ))))),
                Function::Tan => Items::One(Box::new(Ast::Nonzero(Box::new(application(
                    Function::Cos,
                    argument,
                    Sort::Complex,
                ))))),
                _ => Items::Empty,
            };
            joined(domains(argument), here)
        }
        Kind::Power(base, exponent) => {
            let here = match &exponent.kind {
                Kind::Literal(_, false) => Items::Empty,
                Kind::Literal(_, true) => {
                    Items::One(Box::new(Ast::Nonzero(Box::new(value(base, Sort::Complex)))))
                }
                _ => Items::One(Box::new(Ast::PowerDefined(
                    Box::new(value(base, Sort::Complex)),
                    Box::new(value(exponent, Sort::Complex)),
                ))),
            };
            joined(joined(domains(base), domains(exponent)), here)
        }
    }
}
