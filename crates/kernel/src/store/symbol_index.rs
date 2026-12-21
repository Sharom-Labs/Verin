//! Borrowed symbol lookups in the same index used for publication. The
//! index has one table per workspace even when it contains a mix of plain,
//! decorated, and fresh symbols.

use std::borrow::Borrow;
use std::collections::HashMap;
use std::hash::{Hash, Hasher};

use super::SymbolKey;
use crate::{Decorations, Expr};

#[derive(PartialEq, Eq, Hash)]
enum Key<'a> {
    Named(&'a str, Option<&'a Decorations>),
    Fresh(u128, u32, &'a Decorations),
}

trait Lookup {
    fn key(&self) -> Key<'_>;
}

impl Lookup for SymbolKey {
    fn key(&self) -> Key<'_> {
        match self {
            Self::Named { name, decorations } => {
                Key::Named(name, (!decorations.is_empty()).then_some(decorations))
            }
            Self::Fresh {
                invocation,
                local_index,
                decorations,
            } => Key::Fresh(*invocation, *local_index, decorations),
        }
    }
}

impl Hash for SymbolKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.key().hash(state);
    }
}

struct Plain<'a>(&'a str);

impl Lookup for Plain<'_> {
    fn key(&self) -> Key<'_> {
        Key::Named(self.0, None)
    }
}

// HashMap requires the borrowed key to hash and compare as the owned key
// does. Both implementations use the same structural view above.
impl<'a> Borrow<dyn Lookup + 'a> for SymbolKey {
    fn borrow(&self) -> &(dyn Lookup + 'a) {
        self
    }
}

impl Hash for dyn Lookup + '_ {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.key().hash(state);
    }
}

impl PartialEq for dyn Lookup + '_ {
    fn eq(&self, other: &Self) -> bool {
        self.key() == other.key()
    }
}

impl Eq for dyn Lookup + '_ {}

pub(super) fn find_plain(index: &HashMap<SymbolKey, Expr>, name: &str) -> Option<Expr> {
    index.get(&Plain(name) as &dyn Lookup).copied()
}
