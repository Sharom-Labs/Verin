//! A checked walk over JSON values: every read names its place in the file,
//! and objects reject keys the schema does not allow
//! (`additionalProperties: false`), so format changes fail loudly here.

use serde_json::{Map, Value};

use super::FormatError;

/// An object being read, with the keys it may have.
pub(crate) struct Object<'v> {
    map: &'v Map<String, Value>,
    pub(crate) path: String,
}

impl<'v> Object<'v> {
    /// `value` as an object whose keys are all in `required` or
    /// `optional`, and that has every key of `required`.
    pub(crate) fn new(
        value: &'v Value,
        path: &str,
        required: &[&str],
        optional: &[&str],
    ) -> Result<Object<'v>, FormatError> {
        let map = value
            .as_object()
            .ok_or_else(|| FormatError::at(path, "an object is expected"))?;
        for key in map.keys() {
            if !required.contains(&key.as_str()) && !optional.contains(&key.as_str()) {
                return Err(FormatError::at(path, format!("unknown key {key:?}")));
            }
        }
        for key in required {
            if !map.contains_key(*key) {
                return Err(FormatError::at(path, format!("missing key {key:?}")));
            }
        }
        Ok(Object {
            map,
            path: path.into(),
        })
    }

    pub(crate) fn place(&self, key: &str) -> String {
        format!("{}.{key}", self.path)
    }

    pub(crate) fn get(&self, key: &str) -> Option<&'v Value> {
        self.map.get(key)
    }

    pub(crate) fn value(&self, key: &str) -> Result<&'v Value, FormatError> {
        self.map
            .get(key)
            .ok_or_else(|| FormatError::at(&self.path, format!("missing key {key:?}")))
    }

    pub(crate) fn string(&self, key: &str) -> Result<&'v str, FormatError> {
        self.value(key)?
            .as_str()
            .ok_or_else(|| FormatError::at(&self.place(key), "a string is expected"))
    }

    pub(crate) fn optional_string(&self, key: &str) -> Result<Option<&'v str>, FormatError> {
        match self.map.get(key) {
            None => Ok(None),
            Some(value) => value
                .as_str()
                .map(Some)
                .ok_or_else(|| FormatError::at(&self.place(key), "a string is expected")),
        }
    }

    /// `key` equal to `expected` (a schema `const`).
    pub(crate) fn constant(&self, key: &str, expected: &str) -> Result<(), FormatError> {
        let found = self.string(key)?;
        if found != expected {
            return Err(FormatError::at(
                &self.place(key),
                format!("{expected:?} is expected, found {found:?}"),
            ));
        }
        Ok(())
    }

    pub(crate) fn boolean(&self, key: &str) -> Result<bool, FormatError> {
        self.value(key)?
            .as_bool()
            .ok_or_else(|| FormatError::at(&self.place(key), "a boolean is expected"))
    }

    pub(crate) fn integer(&self, key: &str) -> Result<i64, FormatError> {
        integer(self.value(key)?, &self.place(key))
    }

    pub(crate) fn array(&self, key: &str) -> Result<&'v [Value], FormatError> {
        self.value(key)?
            .as_array()
            .map(Vec::as_slice)
            .ok_or_else(|| FormatError::at(&self.place(key), "an array is expected"))
    }

    pub(crate) fn object(&self, key: &str) -> Result<&'v Map<String, Value>, FormatError> {
        self.value(key)?
            .as_object()
            .ok_or_else(|| FormatError::at(&self.place(key), "an object is expected"))
    }
}

/// A JSON integer that fits 64 bits. Larger integers and numbers with a
/// fraction are refused, never rounded.
pub(crate) fn integer(value: &Value, path: &str) -> Result<i64, FormatError> {
    value
        .as_i64()
        .ok_or_else(|| FormatError::at(path, "an integer within 64 bits is expected"))
}

/// Whether `text` matches `^[a-z][a-z0-9_]*$` (rule-set and profile names,
/// and each dotted part of a rule id).
pub(crate) fn is_lower_name(text: &str) -> bool {
    let mut characters = text.chars();
    characters.next().is_some_and(|c| c.is_ascii_lowercase())
        && characters.all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_')
}

/// A rule id: at least two dotted lower-case names (V1-R-001).
pub(crate) fn is_rule_id(text: &str) -> bool {
    let parts: Vec<&str> = text.split('.').collect();
    parts.len() >= 2 && parts.iter().all(|part| is_lower_name(part))
}

/// A variable name: `^[A-Za-z][A-Za-z0-9_]*$`.
pub(crate) fn is_variable_name(text: &str) -> bool {
    let mut characters = text.chars();
    characters.next().is_some_and(|c| c.is_ascii_alphabetic())
        && characters.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// `sha256:` and 64 lower-case hexadecimal digits.
pub(crate) fn is_sha256(text: &str) -> bool {
    text.strip_prefix("sha256:")
        .is_some_and(|hex| hex.len() == 64 && hex.chars().all(is_lower_hex))
}

/// 40 lower-case hexadecimal digits (a git revision).
pub(crate) fn is_revision(text: &str) -> bool {
    text.len() == 40 && text.chars().all(is_lower_hex)
}

fn is_lower_hex(c: char) -> bool {
    c.is_ascii_digit() || ('a'..='f').contains(&c)
}

/// `leanprover/lean4:vMAJOR.MINOR.PATCH`, optionally `-rcN`.
pub(crate) fn is_lean_toolchain(text: &str) -> bool {
    let Some(version) = text.strip_prefix("leanprover/lean4:v") else {
        return false;
    };
    let (numbers, candidate) = match version.split_once("-rc") {
        Some((numbers, rc)) => (numbers, Some(rc)),
        None => (version, None),
    };
    let digits = |s: &str| !s.is_empty() && s.chars().all(|c| c.is_ascii_digit());
    numbers.split('.').count() == 3
        && numbers.split('.').all(digits)
        && candidate.is_none_or(digits)
}
