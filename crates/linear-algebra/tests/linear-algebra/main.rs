use std::sync::Arc;
use cedar::*;

#[test]
fn scratch() {
    let workspace = Workspace::new(cedar::registry());
    let run = Run::unlimited();
    workspace.run(Arc::new(Settings::default()), &run, |ctx| {
        for text in ["(1+I)**2", "I*I", "(45/32 - 37*I/16)*(1/4 + I/2)", "(1+x)*(1-x) - (1-x)**2"] {
            let e = ctx.parse(text, ParseOptions::default())?;
            let x = ctx.expand(e, ExpandOptions::default());
            let shown = match x { Ok(x) => ctx.to_text(x, ToTextOptions::default())?, Err(err) => format!("ERR {err}") };
            println!("{text} -> {} -> {shown}", ctx.to_text(e, ToTextOptions::default())?);
        }
        let e = ctx.parse("(x**2-1)/(x-1)", ParseOptions::default())?;
        let c = ctx.cancel(e, CancelOptions::default())?;
        println!("cancel {}", ctx.to_text(c, ToTextOptions::default())?);
        let e = ctx.parse("(x**2-1)/(x-1)/x", ParseOptions::default())?;
        let c = ctx.cancel(e, CancelOptions::default())?;
        println!("cancel {}", ctx.to_text(c, ToTextOptions::default())?);
        Ok::<_, Error>(())
    }).unwrap();
}
