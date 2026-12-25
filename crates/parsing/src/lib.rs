//! `Expression.parse`: math text into expressions, and the table of every
//! special character the parser accepts.
//!
//! Names resolve in the workspace. Construction goes through `ctx` with
//! function identifiers from the kernel and the registry, so this crate
//! compiles against the kernel only.

mod characters;
mod grammar;
mod lexer;
mod resolve;
mod source;
mod token;

use verin_kernel::{Ctx, Error, ErrorKind, Expr, RegistrationError, RegistryBuilder, Value};

pub use characters::{CHARACTERS, Character, Meaning, Operator, character};

// Bound the recursive descent before any expression exists. An unmatched
// delimiter can exhaust the stack just as easily as a valid function call.
#[cfg(target_family = "wasm")]
const MAX_NESTING: usize = 32;
#[cfg(not(target_family = "wasm"))]
const MAX_NESTING: usize = verin_kernel::MAX_EXPRESSION_DEPTH as usize;

#[cold]
fn too_deep() -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "text".into(),
        },
        format!("input nesting exceeds {MAX_NESTING} levels; use a shallower expression"),
    )
}

/// Operations registered by this area.
pub const OPERATIONS: &[&str] = &["parse", "characters"];

/// Registers `parse` and `characters`.
pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.operation("parse", parse_operation)?;
    builder.operation("characters", characters::catalogue)
}

/// Reads `text`. With `hold`, every number and name is held, so nothing
/// combines: `parse("x + x", hold=True)` stays `x + x`.
pub fn parse(ctx: &Ctx<'_>, text: &str, hold: bool) -> Result<Expr, Error> {
    grammar::parse(ctx, text, hold)
}

fn parse_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    match arguments {
        [Value::Text(text), Value::Bool(hold)] => Ok(Value::Expr(parse(ctx, text, *hold)?)),
        _ => Err(Error::new(
            ErrorKind::InvalidArgument {
                parameter: "text".into(),
            },
            "parse takes text and hold=True or False",
        )),
    }
}
