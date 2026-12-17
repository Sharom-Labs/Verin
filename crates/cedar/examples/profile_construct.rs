use cedar::*;
use std::hint::black_box;
use std::sync::Arc;

fn main() {
    let which = std::env::args().nth(1).unwrap_or_else(|| "add".into());
    let n: u64 = std::env::args()
        .nth(2)
        .map(|s| s.parse().unwrap())
        .unwrap_or(5_000_000);
    let workspace = Workspace::new(cedar::registry());
    let run = Run::unlimited();
    workspace
        .run(Arc::new(Settings::default()), &run, |ctx| {
            let x = ctx.symbol("x", SymbolOptions::default())?;
            let y = ctx.symbol("y", SymbolOptions::default())?;
            let m1 = ctx.integer(Integer::from_i64(-1))?;
            let terms: Vec<Expr> = (0..100)
                .map(|i| {
                    ctx.symbol(&format!("s{i}"), SymbolOptions::default())
                        .unwrap()
                })
                .collect();
            for _ in 0..n {
                match which.as_str() {
                    "add" => {
                        black_box(ctx.add(black_box(x), black_box(y))?);
                    }
                    "div" => {
                        let p = ctx.power(black_box(x), m1)?;
                        black_box(ctx.multiply(x, p)?);
                    }
                    "sum" => {
                        let mut s = terms[0];
                        for &t in &terms[1..] {
                            s = ctx.add(s, t)?;
                        }
                        black_box(s);
                    }
                    _ => panic!(),
                }
            }
            Ok::<_, Error>(())
        })
        .unwrap();
}
