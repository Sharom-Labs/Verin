use cedar::*;
use std::hint::black_box;
use std::sync::Arc;
fn main() {
    let workspace = Workspace::new(registry());
    let run = Run::unlimited();
    workspace.run(Arc::new(Settings::default()), &run, |ctx| {
        let n = 500_000usize;
        let pool: Vec<Expr> = (0..n + 16)
            .map(|i| {
                ctx.symbol(&format!("s{i}"), SymbolOptions::default())
                    .unwrap()
            })
            .collect();
        eprintln!("start");
        let start = std::time::Instant::now();
        for k in 1..12 {
            for i in 0..n {
                black_box(ctx.add(pool[i], pool[i + k]).unwrap());
            }
        }
        eprintln!("{:?}", start.elapsed());
        std::process::exit(0);
    });
}
