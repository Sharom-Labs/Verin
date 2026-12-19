//! "Did you mean" data for other systems' spellings.

/// A foreign spelling is a diagnostic hint, never a callable alias.
pub fn elementary_name(name: &str) -> Option<&'static str> {
    Some(match name {
        "asin" => "arcsin",
        "acos" => "arccos",
        "atan" => "arctan",
        "atan2" | "arctan2" => "arctan(x=…, y=…)",
        "asinh" | "arcsinh" => "arsinh",
        "acosh" | "arccosh" => "arcosh",
        "atanh" | "arctanh" => "artanh",
        _ => return None,
    })
}

/// Registry name of the construct shown in an elementary diagnostic.
pub fn elementary_lookup_name(suggestion: &str) -> &str {
    match suggestion {
        "arctan(x=…, y=…)" => "arctan_xy",
        name => name,
    }
}
