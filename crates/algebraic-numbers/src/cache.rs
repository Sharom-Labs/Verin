//! Isolations and irreducibility are derived from the polynomial alone, so
//! they are kept outside the canonical node: a small per-thread cache keyed
//! by the polynomial's value (valid across workspaces; nothing about a
//! workspace is in it).

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use verin_kernel::{Ctx, Error};
use verin_polynomials::{IntegerPolynomial, RealInterval, RootIsolation};

use crate::polynomial_error;

/// Entries kept before the cache starts over.
const CAPACITY: usize = 256;

#[derive(Clone)]
enum Isolation {
    Real(Rc<Vec<RealInterval>>),
    All(Rc<RootIsolation>),
}

#[derive(Default)]
struct Entry {
    isolation: Option<Isolation>,
    irreducible: bool,
}

thread_local! {
    static ISOLATIONS: RefCell<HashMap<IntegerPolynomial, Entry>> =
        RefCell::new(HashMap::new());
}

fn get(polynomial: &IntegerPolynomial) -> Option<Isolation> {
    ISOLATIONS.with(|cache| cache.borrow().get(polynomial)?.isolation.clone())
}

fn update(polynomial: &IntegerPolynomial, set: impl FnOnce(&mut Entry)) {
    ISOLATIONS.with(|cache| {
        let mut cache = cache.borrow_mut();
        if let Some(entry) = cache.get_mut(polynomial) {
            set(entry);
        } else {
            if cache.len() >= CAPACITY {
                cache.clear();
            }
            let mut entry = Entry::default();
            set(&mut entry);
            cache.insert(polynomial.clone(), entry);
        }
    });
}

pub(crate) fn is_known_irreducible(polynomial: &IntegerPolynomial) -> bool {
    ISOLATIONS.with(|cache| {
        cache
            .borrow()
            .get(polynomial)
            .is_some_and(|entry| entry.irreducible)
    })
}

/// Remember a factor only after exact factorization found it irreducible.
pub(crate) fn remember_irreducible(polynomial: &IntegerPolynomial) {
    update(polynomial, |entry| entry.irreducible = true);
}

/// Facts and real roots do not need to separate or order the non-real roots.
pub(crate) fn with_real<T>(
    ctx: &Ctx<'_>,
    polynomial: &IntegerPolynomial,
    read: impl FnOnce(&[RealInterval]) -> T,
) -> Result<T, Error> {
    Ok(match get(polynomial) {
        Some(Isolation::All(found)) => read(&found.real),
        Some(Isolation::Real(found)) => read(&found),
        None => {
            let found = Rc::new(
                polynomial
                    .isolate_real_roots(ctx.run())
                    .map_err(polynomial_error)?,
            );
            let result = read(&found);
            update(polynomial, |entry| {
                entry.isolation = Some(Isolation::Real(found))
            });
            result
        }
    })
}

/// Every root of a square-free polynomial, isolated, in root order.
pub(crate) fn isolation(
    ctx: &Ctx<'_>,
    polynomial: &IntegerPolynomial,
) -> Result<Rc<RootIsolation>, Error> {
    if let Some(Isolation::All(found)) = get(polynomial) {
        return Ok(found);
    }
    let computed = Rc::new(
        polynomial
            .isolate_roots(ctx.run())
            .map_err(polynomial_error)?,
    );
    update(polynomial, |entry| {
        entry.isolation = Some(Isolation::All(computed.clone()))
    });
    Ok(computed)
}
