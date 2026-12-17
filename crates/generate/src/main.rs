//! `just generate`: writes the API and bindings from the declarations.

use std::process::ExitCode;

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    ExitCode::from(cedar_generate::run(
        &arguments,
        &cedar_declarations::operations(),
    ))
}
