//! Isolations are derived data, recomputed from the polynomial alone, so
//! they are kept outside the canonical node: a small per-thread cache keyed
//! by the polynomial's value (valid across workspaces; nothing about a
//! workspace is in it).

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use verin_kernel::{Ctx, Error};
use verin_polynomials::{IntegerPolynomial, RootIsolation};

use crate::polynomial_error;

/// Entries kept before the cache starts over.
const CAPACITY: usize = 256;

thread_local! {
    static ISOLATIONS: RefCell<HashMap<IntegerPolynomial, Rc<RootIsolation>>> =
        RefCell::new(HashMap::new());
}

/// Every root of a square-free polynomial, isolated, in root order.
pub(crate) fn isolation(
    ctx: &Ctx<'_>,
    polynomial: &IntegerPolynomial,
) -> Result<Rc<RootIsolation>, Error> {
    if let Some(found) = ISOLATIONS.with(|cache| cache.borrow().get(polynomial).cloned()) {
        return Ok(found);
    }
    let computed = Rc::new(
        polynomial
            .isolate_roots(ctx.run())
            .map_err(polynomial_error)?,
    );
    ISOLATIONS.with(|cache| {
        let mut cache = cache.borrow_mut();
        if cache.len() >= CAPACITY {
            cache.clear();
        }
        cache.insert(polynomial.clone(), computed.clone());
    });
    Ok(computed)
}
