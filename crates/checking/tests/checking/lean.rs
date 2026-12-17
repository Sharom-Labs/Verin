use std::path::PathBuf;
use std::process::Command;

use cedar_checking::lean::to_lean;
use cedar_checking::{record, rewrite_chain};
use cedar_kernel::*;

use crate::support::*;

/// `assume(x^y, y = 0)`: the rebuild cites `exponentZero`.
fn zero_exponent_script(ctx: &Ctx<'_>) -> Result<String, Error> {
    let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
    let power = ctx.power(x, y)?;
    let condition = relation(ctx, BuiltinFunction::Equal, y, int(ctx, 0));
    let (result, recording) = record(ctx, |ctx| assume(ctx, power, condition));
    let certificate = recording.certificate(ctx, result?)?;
    to_lean(ctx, &certificate, "zero_exponent")
}

#[test]
fn scripts_are_deterministic_and_cite_the_steps_theorems() {
    let first = with_ctx(zero_exponent_script);
    let second = with_ctx(zero_exponent_script);
    assert_eq!(first, second);
    assert!(
        first.contains("theorem zero_exponent (x : ℂ) (y : ℂ)"),
        "{first}"
    );
    assert!(first.contains("Cedar.Rules.exponentZero"), "{first}");
    assert!(first.contains("import Cedar.Rules.Powers"));
}

#[test]
fn unknown_theorems_have_no_script() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let step = ConstructionStep {
            function: BuiltinFunction::Power.id(),
            arguments: vec![x, int(ctx, 1)],
            output: x,
            conditions: Vec::new(),
            assumed: Vec::new(),
            theorems: vec![theorem("Cedar.Rules.noSuchTheorem")],
        };
        let claim = relation(ctx, BuiltinFunction::Equal, x, x);
        let certificate = rewrite_chain(ctx, claim, &[step])?;
        assert!(to_lean(ctx, &certificate, "unknown").is_err());
        Ok(())
    });
}

/// The Lean project to check scripts in: `CEDAR_LEAN_PROJECT`, else this
/// repository's `lean/` when its Mathlib is already built. Never a project
/// without a built Mathlib: `lake` would fetch a 7 GB copy.
fn lean_project() -> PathBuf {
    if let Some(path) = std::env::var_os("CEDAR_LEAN_PROJECT") {
        return PathBuf::from(path);
    }
    let own = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    assert!(
        own.join(".lake/packages/mathlib").is_dir(),
        "set CEDAR_LEAN_PROJECT to a Lean project of this repository with Mathlib built"
    );
    own
}

#[test]
#[ignore = "slow: runs lake"]
fn lean_accepts_generated_scripts() {
    let scripts = [
        ("zero_exponent", with_ctx(zero_exponent_script)),
        (
            "simplified",
            with_ctx(|ctx| {
                let x = symbol(ctx, "x");
                let e = ctx.add(ctx.power(x, int(ctx, 2))?, int(ctx, 1))?;
                let (result, recording) = record(ctx, |ctx| simplify(ctx, e));
                let certificate = recording.certificate(ctx, result?)?;
                to_lean(ctx, &certificate, "simplified")
            }),
        ),
    ];
    let project = lean_project();
    let scratch = project.join("CedarScratch");
    std::fs::create_dir_all(&scratch).unwrap();
    for (name, script) in scripts {
        let file = scratch.join(format!("{name}.lean"));
        std::fs::write(&file, &script).unwrap();
        let output = Command::new("lake")
            .args(["env", "lean"])
            .arg(&file)
            .current_dir(&project)
            .output()
            .expect("lake must be on PATH (elan)");
        assert!(
            output.status.success(),
            "Lean rejected {name}:\n{script}\n{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }
}
