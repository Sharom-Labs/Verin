use std::sync::Arc;
use cedar::*;

#[test]
fn scratch() {
    let workspace = Workspace::new(cedar::registry());
    let run = Run::unlimited();
    workspace.run(Arc::new(Settings::default()), &run, |ctx| {
        let show = |e: Expr| ctx.to_text(e, ToTextOptions::default()).unwrap();
        let p = |t: &str| ctx.parse(t, ParseOptions::default()).unwrap();
        let m = |rows: &[&[&str]]| {
            let rows: Vec<Vec<Expr>> = rows.iter().map(|r| r.iter().map(|t| p(t)).collect()).collect();
            ctx.matrix(&rows, MatrixOptions::default()).unwrap()
        };
        let a = m(&[&["1", "2"], &["3", "4"]]);
        println!("A = {}", show(a));
        let d = ctx.determinant(a, DeterminantOptions::default())?;
        println!("det pending -> {}", show(ctx.force(d)?));
        let i = ctx.force(ctx.inverse(a, InverseOptions::default())?)?;
        println!("inv {}", show(i));
        println!("A*inv {}", show(ctx.matrix_multiply(a, i, MatrixMultiplyOptions::default())?));
        let s = m(&[&["a", "b"], &["c", "d"]]);
        println!("sym inv {}", show(ctx.force(ctx.inverse(s, InverseOptions::default())?)?));
        println!("sym det {}", show(ctx.force(ctx.determinant(s, DeterminantOptions::default())?)?));
        let b = m(&[&["5"], &["6"]]);
        println!("solve {}", show(ctx.linear_solve(a, b, LinearSolveOptions::default())?));
        println!("sym solve {}", show(ctx.linear_solve(s, b, LinearSolveOptions::default())?));
        let sing = m(&[&["1", "2", "3"], &["2", "4", "6"]]);
        println!("rref {}", show(ctx.row_reduce(sing, RowReduceOptions::default())?));
        println!("rank {:?}", ctx.rank(sing, RankOptions::default())?);
        for v in ctx.null_space(sing, NullSpaceOptions::default())? { println!("null {}", show(v)); }
        let b2 = m(&[&["1"], &["2"]]);
        println!("family {}", show(ctx.linear_solve(sing, b2, LinearSolveOptions::default())?));
        let x = p("x");
        println!("charpoly {}", show(ctx.characteristic_polynomial(a, x, CharacteristicPolynomialOptions::default())?));
        println!("sym charpoly {}", show(ctx.characteristic_polynomial(s, x, CharacteristicPolynomialOptions::default())?));
        println!("sym rref {}", show(ctx.row_reduce(s, RowReduceOptions::default())?));
        println!("transpose {}", show(ctx.transpose(sing, TransposeOptions::default())?));
        println!("trace {}", show(ctx.trace(s, TraceOptions::default())?));
        println!("shape {:?}", ctx.shape(sing, ShapeOptions::default())?.iter().map(|e| show(*e)).collect::<Vec<_>>());
        let singular = m(&[&["1", "2"], &["2", "4"]]);
        println!("singular inv {:?}", ctx.force(ctx.inverse(singular, InverseOptions::default())?).map_err(|e| e.to_string()));
        let c = m(&[&["1/2 + I", "2"], &["3", "4*I"]]);
        println!("complex det {}", show(ctx.force(ctx.determinant(c, DeterminantOptions::default())?)?));
        println!("complex inv {}", show(ctx.force(ctx.inverse(c, InverseOptions::default())?)?));
        Ok::<_, Error>(())
    }).unwrap();
}
