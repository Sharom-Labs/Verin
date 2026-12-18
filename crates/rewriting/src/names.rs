//! Placeholder names as integers.
//!
//! Expressions have no text node, and placeholders must never be registered
//! in the workspace's names (so `PatternVariable("a")` and `Symbol("a")`
//! coexist). A free placeholder's name is therefore stored as an integer:
//! its UTF-8 bytes, least significant first, below a sentinel byte `1`, so
//! every name has exactly one encoding and names never collide.

use verin_kernel::{Ctx, Error, ErrorKind, Expr, Integer, NodeView};

pub(crate) fn encode(ctx: &Ctx<'_>, name: &str) -> Result<Expr, Error> {
    if name.is_empty() || name.chars().any(char::is_whitespace) {
        return Err(Error::new(
            ErrorKind::InvalidArgument {
                parameter: "name".into(),
            },
            format!(
                "'{name}' is not a valid placeholder name: names are nonempty and contain no spaces"
            ),
        ));
    }
    let mut bytes = name.as_bytes().to_vec();
    bytes.push(1);
    let limbs = bytes
        .chunks(8)
        .map(|chunk| {
            let mut limb = [0u8; 8];
            limb[..chunk.len()].copy_from_slice(chunk);
            u64::from_le_bytes(limb)
        })
        .collect();
    ctx.integer(Integer::from_sign_and_limbs(false, limbs))
}

/// The name a free placeholder was given, or `None` if `e` is not an
/// encoded name.
pub(crate) fn decode(ctx: &Ctx<'_>, e: Expr) -> Option<String> {
    let NodeView::Integer(value) = ctx.view(e).ok()? else {
        return None;
    };
    if value.is_negative() {
        return None;
    }
    let mut bytes: Vec<u8> = value
        .magnitude_limbs()
        .iter()
        .flat_map(|limb| limb.to_le_bytes())
        .collect();
    while bytes.last() == Some(&0) {
        bytes.pop();
    }
    if bytes.pop() != Some(1) {
        return None;
    }
    String::from_utf8(bytes).ok()
}
