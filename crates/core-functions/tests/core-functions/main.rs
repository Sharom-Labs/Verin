mod add;
mod border;
mod connectives;
mod exact;
mod facts;
mod guards;
mod infinities;
mod minus_one;
mod multiply;
mod negative_bases;
mod piecewise;
mod power;
mod properties;
mod radicals;
mod settled;
mod slots;

use std::sync::Arc;
use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;
use verin_kernel::*;

fn with_context(body: fn(&Ctx<'_>) -> Result<(), Error>) {
    let mut builder = RegistryBuilder::new();
    verin_core_functions::register(&mut builder).unwrap();
    let workspace = Workspace::new(Arc::new(builder.finish(&[]).unwrap()));
    workspace
        .run(Arc::new(Settings::default()), &Run::unlimited(), body)
        .unwrap();
}

fn integer(ctx: &Ctx<'_>, value: i64) -> Expr {
    ctx.integer(Integer::from_i64(value)).unwrap()
}
fn fraction(ctx: &Ctx<'_>, top: i64, bottom: i64) -> Expr {
    let value =
        Rational::new(Integer::from_i64(top), Integer::from_i64(bottom), ctx.run()).unwrap();
    if value.is_integer() {
        ctx.integer(value.numerator().clone()).unwrap()
    } else {
        ctx.rational(value).unwrap()
    }
}
fn symbol(ctx: &Ctx<'_>, name: &str) -> Expr {
    ctx.symbol(name, SymbolOptions::default()).unwrap()
}
fn arguments<'w>(ctx: &Ctx<'w>, expression: Expr, expected: BuiltinFunction) -> &'w [Expr] {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(expression).unwrap()
    else {
        panic!("expected {expected:?}")
    };
    assert_eq!(function, expected.id());
    arguments
}
