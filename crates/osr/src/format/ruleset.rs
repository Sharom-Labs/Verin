//! Reading an OSR v1 rule set (`<ruleset>.osr.json`): the schema's
//! constraints (`schemas/v1/ruleset.schema.json` at the pinned
//! Specification commit) and the consumer checks of V1-C-001.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use serde_json::Value;

use super::json::{
    Object, is_lean_toolchain, is_lower_name, is_revision, is_rule_id, is_sha256, is_variable_name,
};
use super::openmath::read_term;
use super::{FormatError, SUPPORTED_FORMAT};
use crate::model::{Build, Domain, Independence, Rule, RuleSet, Status, Verification};
use crate::term::{CD_BASE, Symbol, Term};

/// Parses and checks a rule set from its JSON text.
pub fn read_ruleset(text: &str) -> Result<RuleSet, FormatError> {
    let value: Value =
        serde_json::from_str(text).map_err(|e| FormatError::at("$", format!("not JSON: {e}")))?;
    read_ruleset_value(&value)
}

/// Checks and reads an already parsed rule set.
pub fn read_ruleset_value(value: &Value) -> Result<RuleSet, FormatError> {
    let top = Object::new(
        value,
        "$",
        &[
            "osr_format",
            "ruleset",
            "expression_encoding",
            "build",
            "symbols",
            "profiles",
            "rules",
        ],
        &[],
    )?;
    let osr_format = top.string("osr_format")?;
    if osr_format != SUPPORTED_FORMAT {
        return Err(FormatError::at(
            "$.osr_format",
            format!(
                "OSR format {osr_format:?} is not supported (this reader knows {SUPPORTED_FORMAT:?}); \
                 update crates/osr/src/format for the new version"
            ),
        ));
    }
    let name = top.string("ruleset")?;
    if !is_lower_name(name) {
        return Err(FormatError::at(
            "$.ruleset",
            "a lower-case name is expected",
        ));
    }
    let encoding = Object::new(
        top.value("expression_encoding")?,
        "$.expression_encoding",
        &["standard", "cdbase"],
        &[],
    )?;
    encoding.constant(
        "standard",
        "OpenMath 2.0 JSON encoding (2019 revision, section 3.3)",
    )?;
    encoding.constant("cdbase", CD_BASE)?;
    let build = read_build(top.value("build")?)?;
    let symbols = top
        .array("symbols")?
        .iter()
        .enumerate()
        .map(|(i, s)| read_symbol_entry(s, &format!("$.symbols[{i}]")))
        .collect::<Result<Vec<_>, _>>()?;
    let declared: BTreeSet<&Symbol> = symbols.iter().collect();
    let mut rules = Vec::new();
    let mut index_of = HashMap::new();
    for (i, rule) in top.array("rules")?.iter().enumerate() {
        let path = format!("$.rules[{i}]");
        let rule = read_rule(rule, &path)?;
        if index_of.insert(rule.id.clone(), i).is_some() {
            return Err(FormatError::at(
                &path,
                format!("duplicate rule id {}", rule.id),
            ));
        }
        let mut used = BTreeSet::new();
        rule.pattern.symbols(&mut used);
        rule.replacement.symbols(&mut used);
        rule.conditions.iter().for_each(|c| c.symbols(&mut used));
        if let Some(missing) = used.iter().find(|s| !declared.contains(s)) {
            return Err(FormatError::at(
                &path,
                format!(
                    "rule {} uses {missing}, which the symbol table lacks (V1-E-003)",
                    rule.id
                ),
            ));
        }
        rules.push(rule);
    }
    let mut profiles = BTreeMap::new();
    for (profile, entry) in top.object("profiles")? {
        let path = format!("$.profiles.{profile}");
        if !is_lower_name(profile) {
            return Err(FormatError::at(
                &path,
                "a lower-case profile name is expected",
            ));
        }
        let entry = Object::new(entry, &path, &["rules"], &[])?;
        let mut indices = Vec::new();
        let mut seen = BTreeSet::new();
        for id in entry.array("rules")? {
            let id = id
                .as_str()
                .ok_or_else(|| FormatError::at(&path, "rule ids are strings"))?;
            let &index = index_of.get(id).ok_or_else(|| {
                FormatError::at(&path, format!("profile references unknown rule {id}"))
            })?;
            if !seen.insert(id) {
                return Err(FormatError::at(&path, format!("rule {id} is listed twice")));
            }
            indices.push(index);
        }
        profiles.insert(profile.clone(), indices);
    }
    Ok(RuleSet {
        name: name.into(),
        osr_format: osr_format.into(),
        build,
        symbols,
        rules,
        profiles,
    })
}

fn read_build(value: &Value) -> Result<Build, FormatError> {
    let build = Object::new(
        value,
        "$.build",
        &[
            "generator",
            "lean_toolchain",
            "mathlib_revision",
            "source_digest",
        ],
        &[],
    )?;
    let lean_toolchain = build.string("lean_toolchain")?;
    let mathlib_revision = build.string("mathlib_revision")?;
    let source_digest = build.string("source_digest")?;
    if !is_lean_toolchain(lean_toolchain)
        || !is_revision(mathlib_revision)
        || !is_sha256(source_digest)
    {
        return Err(FormatError::at(
            "$.build",
            "lean_toolchain, mathlib_revision, or source_digest is malformed",
        ));
    }
    Ok(Build {
        source_digest: source_digest.into(),
        lean_toolchain: lean_toolchain.into(),
        mathlib_revision: mathlib_revision.into(),
        generator: build.string("generator")?.into(),
    })
}

fn read_symbol_entry(value: &Value, path: &str) -> Result<Symbol, FormatError> {
    let entry = Object::new(
        value,
        path,
        &["cd", "name", "uri", "arity", "fragment", "interpretations"],
        &["cd_version", "cd_revision", "cd_date", "cd_sha256"],
    )?;
    let symbol = Symbol::new(entry.string("cd")?, entry.string("name")?);
    if entry.string("uri")? != symbol.uri() {
        return Err(FormatError::at(path, "uri does not match cd and name"));
    }
    if entry.integer("arity")? < 0 {
        return Err(FormatError::at(path, "arity is negative"));
    }
    entry.string("fragment")?;
    for (i, interpretation) in entry.array("interpretations")?.iter().enumerate() {
        let place = format!("{path}.interpretations[{i}]");
        let interpretation = Object::new(
            interpretation,
            &place,
            &[
                "domain",
                "lean",
                "assurance",
                "definedness",
                "justification",
                "obligations",
                "unresolved",
            ],
            &[],
        )?;
        domain(interpretation.string("domain")?, &place)?;
        assurance(interpretation.string("assurance")?, &place)?;
    }
    Ok(symbol)
}

fn domain(text: &str, path: &str) -> Result<Domain, FormatError> {
    Domain::parse(text).ok_or_else(|| FormatError::at(path, format!("unknown domain {text:?}")))
}

fn assurance(text: &str, path: &str) -> Result<(), FormatError> {
    match text {
        "reviewed" | "formally_related" | "provisional" | "unsupported" => Ok(()),
        _ => Err(FormatError::at(path, format!("unknown assurance {text:?}"))),
    }
}

fn read_rule(value: &Value, path: &str) -> Result<Rule, FormatError> {
    let rule = Object::new(
        value,
        path,
        &[
            "id",
            "description",
            "variables",
            "pattern",
            "replacement",
            "conditions",
            "orientation",
            "applicability",
            "profiles",
            "priority",
            "symbols",
            "provenance",
            "verification",
            "findings",
        ],
        &["independent", "legacy_id"],
    )?;
    let id = rule.string("id")?;
    if !is_rule_id(id) {
        return Err(FormatError::at(
            path,
            format!("{id:?} is not a rule id (V1-R-001)"),
        ));
    }
    rule.constant("orientation", "forward")?;
    rule.constant("applicability", "defined_pattern")?;
    let priority = rule.integer("priority")?;
    let variables = rule
        .array("variables")?
        .iter()
        .enumerate()
        .map(
            |(i, v)| match read_term(v, &format!("{}[{i}]", rule.place("variables")))? {
                Term::Variable(name) => Ok(name),
                _ => Err(FormatError::at(path, "variables are OMV")),
            },
        )
        .collect::<Result<Vec<_>, _>>()?;
    let pattern = read_term(rule.value("pattern")?, &rule.place("pattern"))?;
    let replacement = read_term(rule.value("replacement")?, &rule.place("replacement"))?;
    let conditions = rule
        .array("conditions")?
        .iter()
        .enumerate()
        .map(|(i, c)| read_term(c, &format!("{}[{i}]", rule.place("conditions"))))
        .collect::<Result<Vec<_>, _>>()?;
    let independent = match rule.get("independent") {
        None => Vec::new(),
        Some(_) => rule
            .array("independent")?
            .iter()
            .map(|entry| {
                let entry =
                    Object::new(entry, &rule.place("independent"), &["variable", "of"], &[])?;
                Ok(Independence {
                    variable: entry.string("variable")?.into(),
                    of: entry.string("of")?.into(),
                })
            })
            .collect::<Result<Vec<_>, FormatError>>()?,
    };
    let verification = rule
        .array("verification")?
        .iter()
        .enumerate()
        .map(|(i, v)| read_verification(v, &format!("{}[{i}]", rule.place("verification"))))
        .collect::<Result<Vec<_>, _>>()?;
    for (key, item) in [
        ("profiles", "profile"),
        ("symbols", "symbol"),
        ("findings", "finding"),
    ] {
        if rule.array(key)?.iter().any(|v| !v.is_string()) {
            return Err(FormatError::at(
                &rule.place(key),
                format!("each {item} is a string"),
            ));
        }
    }
    let provenance = Object::new(
        rule.value("provenance")?,
        &rule.place("provenance"),
        &["method", "sources"],
        &[],
    )?;
    match provenance.string("method")? {
        "authored" | "transcribed" | "converted" | "derived" => {}
        other => {
            return Err(FormatError::at(
                &provenance.path,
                format!("unknown method {other:?}"),
            ));
        }
    }
    let checked = Rule {
        id: id.into(),
        legacy_id: rule.optional_string("legacy_id")?.map(Into::into),
        priority,
        variables,
        independent,
        pattern,
        replacement,
        conditions,
        verification,
    };
    check_rule(&checked, path)?;
    Ok(checked)
}

fn read_verification(value: &Value, path: &str) -> Result<Verification, FormatError> {
    let record = Object::new(
        value,
        path,
        &[
            "domain",
            "carrier",
            "status",
            "certified",
            "mapping_assurance",
            "prover",
            "lean_toolchain",
            "mathlib_revision",
            "source_digest",
            "module",
            "axioms",
        ],
        &["theorem", "statement"],
    )?;
    record.constant("prover", "lean4")?;
    let status = record.string("status")?;
    let status = Status::parse(status)
        .ok_or_else(|| FormatError::at(path, format!("unknown status {status:?}")))?;
    let certified = record.boolean("certified")?;
    let theorem = record.optional_string("theorem")?.map(String::from);
    if status == Status::Proved && (theorem.is_none() || record.get("statement").is_none()) {
        return Err(FormatError::at(
            path,
            "a proved record names its theorem and statement",
        ));
    }
    if certified && status != Status::Proved {
        return Err(FormatError::at(
            path,
            "only a proved record is certified (V1-V-003)",
        ));
    }
    if status == Status::Unproved && theorem.is_some() {
        return Err(FormatError::at(
            path,
            "an unproved record carries no theorem (V1-V-006)",
        ));
    }
    let mapping = record.string("mapping_assurance")?;
    assurance(mapping, path)?;
    if certified && !matches!(mapping, "reviewed" | "formally_related") {
        return Err(FormatError::at(
            path,
            "a certified record has reviewed or formally related symbols",
        ));
    }
    for axiom in record.array("axioms")? {
        match axiom.as_str() {
            Some("propext" | "Classical.choice" | "Quot.sound") => {}
            _ => {
                return Err(FormatError::at(
                    path,
                    "axioms are within propext, Classical.choice, and Quot.sound (V1-V-002)",
                ));
            }
        }
    }
    Ok(Verification {
        domain: domain(record.string("domain")?, path)?,
        status,
        certified,
        theorem,
    })
}

/// V1-R-002, V1-R-005b, and V1-E-002b for one rule.
fn check_rule(rule: &Rule, path: &str) -> Result<(), FormatError> {
    let declared: BTreeSet<&String> = rule.variables.iter().collect();
    let mut in_pattern = BTreeSet::new();
    rule.pattern.variables(&mut in_pattern);
    let mut elsewhere = BTreeSet::new();
    rule.replacement.variables(&mut elsewhere);
    rule.conditions
        .iter()
        .for_each(|c| c.variables(&mut elsewhere));
    if let Some(v) = in_pattern
        .iter()
        .chain(&elsewhere)
        .find(|v| !declared.contains(v))
    {
        return Err(FormatError::at(
            path,
            format!("variable {v} is not declared (V1-R-002)"),
        ));
    }
    let mut in_replacement = BTreeSet::new();
    rule.replacement.variables(&mut in_replacement);
    if let Some(v) = in_replacement.iter().find(|v| !in_pattern.contains(*v)) {
        return Err(FormatError::at(
            path,
            format!("the replacement uses {v}, which the pattern does not bind (V1-R-002)"),
        ));
    }
    if matches!(rule.pattern, Term::Variable(_)) {
        return Err(FormatError::at(
            path,
            "the pattern is a bare variable (V1-R-002)",
        ));
    }
    for constraint in &rule.independent {
        if !is_variable_name(&constraint.variable)
            || !in_pattern.contains(&constraint.variable)
            || !in_pattern.contains(&constraint.of)
        {
            return Err(FormatError::at(
                path,
                "an independence constraint names a variable the pattern lacks (V1-R-005b)",
            ));
        }
    }
    let antiderivative =
        matches!(&rule.pattern, Term::Apply(head, _) if head.is("calculus1", "int"));
    if rule.pattern.has_residual()
        || rule.conditions.iter().any(Term::has_residual)
        || (rule.replacement.has_residual() && !antiderivative)
    {
        return Err(FormatError::at(
            path,
            "residual integrals occur only in the replacement of an antiderivative rule (V1-E-002b)",
        ));
    }
    Ok(())
}
