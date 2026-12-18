//! Multivariate GCDs with known coprime cofactors. The height sweep
//! drives Brown's fallback; the n=4 trial is the Mathematica comparison.

use verin::*;

use crate::session::{Program, Session};

fn gcd(session: &Session<'_, '_>, common: &str, cofactor: &str) -> Result<String, Error> {
    let ctx = session.ctx();
    let expanded = |s: &str| {
        ctx.force(ctx.expand(
            ctx.parse(s, ParseOptions::default())?,
            ExpandOptions::default(),
        )?)
    };
    let a = expanded(&format!("({common})*({cofactor})"))?;
    let b = expanded(&format!("({common})*(({cofactor}) + 1)"))?;
    let expected = expanded(common)?;
    let result = session.measure(|| ctx.force(ctx.gcd(a, b, GcdOptions::default())?))?;
    if ctx.force(ctx.expand(result, ExpandOptions::default())?)? != expected {
        return Err(Error::new(ErrorKind::Internal, "wrong multivariate gcd"));
    }
    Ok("verified gcd".into())
}

fn mathematica_trial(session: &Session<'_, '_>) -> Result<String, Error> {
    gcd(session, "(1+x+y+z)^4+1", "(1+x+y+z)^4+2")
}

fn height_small(session: &Session<'_, '_>) -> Result<String, Error> {
    gcd(session, "(1+x+y+z)^2+2^6400", "x+y+1")
}

fn height_medium(session: &Session<'_, '_>) -> Result<String, Error> {
    gcd(session, "(1+x+y+z)^4+2^6400", "x+y+1")
}

fn height_large(session: &Session<'_, '_>) -> Result<String, Error> {
    gcd(session, "(1+x+y+z)^7+2^6400", "x+y+1")
}

pub(crate) fn programs() -> Vec<(String, Program)> {
    super::prefixed(
        "verin:gcd:",
        &[
            ("mathematica-trial", mathematica_trial),
            ("height-small", height_small),
            ("height-medium", height_medium),
            ("height-large", height_large),
        ],
    )
}
