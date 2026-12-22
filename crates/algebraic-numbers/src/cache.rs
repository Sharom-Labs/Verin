//! Isolations are derived data, recomputed from the polynomial alone, so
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

#[derive(Default)]
struct IndexedRoots {
    real: Option<Rc<Vec<RealInterval>>>,
    irreducible: bool,
}

thread_local! {
    static INDEXED_ROOTS: RefCell<HashMap<IntegerPolynomial, IndexedRoots>> =
        RefCell::new(HashMap::new());
    static ISOLATIONS: RefCell<HashMap<IntegerPolynomial, Rc<RootIsolation>>> =
        RefCell::new(HashMap::new());
}

// Keep small root/enclosure queries on the compact isolation cache. The
// auxiliary data pays for itself on larger factors reused across indices.
pub(crate) fn use_index_cache(polynomial: &IntegerPolynomial) -> bool {
    polynomial.degree().is_some_and(|degree| degree >= 8)
}

fn update_index(polynomial: &IntegerPolynomial, set: impl FnOnce(&mut IndexedRoots)) {
    INDEXED_ROOTS.with(|cache| {
        let mut cache = cache.borrow_mut();
        if let Some(entry) = cache.get_mut(polynomial) {
            set(entry);
        } else {
            if cache.len() >= CAPACITY {
                cache.clear();
            }
            let mut entry = IndexedRoots::default();
            set(&mut entry);
            cache.insert(polynomial.clone(), entry);
        }
    });
}

pub(crate) fn is_known_irreducible(polynomial: &IntegerPolynomial) -> bool {
    use_index_cache(polynomial)
        && INDEXED_ROOTS.with(|cache| {
            cache
                .borrow()
                .get(polynomial)
                .is_some_and(|entry| entry.irreducible)
        })
}

/// Remember a factor only after exact factorization found it irreducible.
pub(crate) fn remember_irreducible(polynomial: &IntegerPolynomial) {
    if use_index_cache(polynomial) {
        update_index(polynomial, |entry| entry.irreducible = true);
    }
}

/// Facts and real roots need only the real prefix. Small queries share
/// the full isolation with subsequent enclosure requests.
pub(crate) fn with_real<T>(
    ctx: &Ctx<'_>,
    polynomial: &IntegerPolynomial,
    read: impl FnOnce(&[RealInterval]) -> T,
) -> Result<T, Error> {
    with_real_mode(ctx, polynomial, read, use_index_cache(polynomial))
}

/// The spectrum can need just the real roots of a small factor even when
/// the non-real roots of that factor are costly to separate.
pub(crate) fn with_real_only<T>(
    ctx: &Ctx<'_>,
    polynomial: &IntegerPolynomial,
    read: impl FnOnce(&[RealInterval]) -> T,
) -> Result<T, Error> {
    with_real_mode(ctx, polynomial, read, true)
}

fn with_real_mode<T>(
    ctx: &Ctx<'_>,
    polynomial: &IntegerPolynomial,
    read: impl FnOnce(&[RealInterval]) -> T,
    real_only: bool,
) -> Result<T, Error> {
    if let Some(all) = full_isolation(polynomial) {
        return Ok(read(&all.real));
    }
    let real = INDEXED_ROOTS.with(|cache| cache.borrow().get(polynomial)?.real.clone());
    if let Some(real) = real {
        return Ok(read(&real));
    }
    if !real_only {
        return Ok(read(&isolation(ctx, polynomial)?.real));
    }
    let real = Rc::new(
        polynomial
            .isolate_real_roots(ctx.run())
            .map_err(polynomial_error)?,
    );
    let result = read(&real);
    update_index(polynomial, |entry| entry.real = Some(real));
    Ok(result)
}

fn full_isolation(polynomial: &IntegerPolynomial) -> Option<Rc<RootIsolation>> {
    ISOLATIONS.with(|cache| cache.borrow().get(polynomial).cloned())
}

/// Every root of a square-free polynomial, isolated, in root order.
pub(crate) fn isolation(
    ctx: &Ctx<'_>,
    polynomial: &IntegerPolynomial,
) -> Result<Rc<RootIsolation>, Error> {
    if let Some(found) = full_isolation(polynomial) {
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
