use std::cell::RefCell;
use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::atomic::{AtomicU32, Ordering};

use cedar_declarations::*;

/// A second simplification operation, for tests of what one more
/// declaration changes.
pub const EXTRA: Operation = Operation {
    name: "sample_rewrite",
    area: Area::Simplification,
    style: CallStyle::Method,
    parameters: &[Parameter::required(
        "expression",
        Type::Expression,
        "The input.",
    )],
    result: Type::Expression,
    lazy: LazyForm::No,
    cacheable: false,
    claim: Claim::Kind {
        kind: "equivalence",
        statement: "The result equals `expression`.",
    },
    certificate: Certification::Kind {
        kind: "rewrite_chain",
        checker: "rewrite_chain",
    },
    documentation: "Rewrites the expression.",
};

/// Every kind of parameter and result the format allows (except integers,
/// which need a kernel re-export first).
pub const RICH: Operation = Operation {
    name: "sample.rich",
    area: Area::Algebra,
    style: CallStyle::Function,
    parameters: &[
        Parameter::required("text", Type::Text, "Some text."),
        Parameter::required("variables", Type::List(&Type::Expression), "Variables."),
        Parameter::required("flag", Type::Bool, "A flag."),
        Parameter::option(
            "method",
            Type::Choice(&["fast", "careful_search"]),
            DefaultValue::Choice("fast"),
            "The method.",
        ),
        Parameter::option(
            "limit",
            Type::Optional(&Type::Expression),
            DefaultValue::Nothing,
            "A limit.",
        ),
        Parameter::keyword(
            "names",
            Type::Optional(&Type::List(&Type::Text)),
            DefaultValue::Nothing,
            "Names.",
        ),
        Parameter::keyword("label", Type::Text, DefaultValue::Text("plain"), "A label."),
    ],
    result: Type::List(&Type::Condition),
    lazy: LazyForm::No,
    cacheable: false,
    claim: Claim::None {
        reason: "A sample.",
    },
    certificate: Certification::None {
        reason: "A sample.",
    },
    documentation: "Exercises every type.",
};

/// A lazy-by-default operation on conditions.
pub const DEFERRED: Operation = Operation {
    name: "sample_deferred",
    area: Area::Conditions,
    style: CallStyle::Method,
    parameters: &[Parameter::required(
        "condition",
        Type::Condition,
        "The condition.",
    )],
    result: Type::Condition,
    lazy: LazyForm::DeferredByDefault,
    cacheable: true,
    claim: Claim::Kind {
        kind: "equivalence",
        statement: "The result is equivalent to `condition`.",
    },
    certificate: Certification::Kind {
        kind: "rewrite_chain",
        checker: "rewrite_chain",
    },
    documentation: "Returns an equivalent condition, later.",
};

/// A small, fixed set of real declarations: the four first areas. Tests
/// that generate from it stay fast however many areas the engine grows;
/// `committed_output_matches_the_declarations` covers every declaration.
pub fn seed() -> Vec<&'static Operation> {
    operations()
        .into_iter()
        .filter(|operation| {
            matches!(
                operation.area,
                Area::Printing | Area::Parsing | Area::Simplification | Area::Conditions
            )
        })
        .collect()
}

/// The contents of the generated file at `path`.
pub fn file<'a>(files: &'a [cedar_generate::OutputFile], path: &str) -> &'a str {
    &files
        .iter()
        .find(|file| file.path == path)
        .unwrap_or_else(|| panic!("{path} not generated"))
        .contents
}

/// A temporary directory standing in for the repository root, removed on drop.
pub struct TemporaryRoot(PathBuf);

impl TemporaryRoot {
    pub fn new() -> TemporaryRoot {
        static NEXT: AtomicU32 = AtomicU32::new(0);
        let name = format!(
            "cedar-generate-test-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        );
        let path = std::env::temp_dir().join(name);
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).unwrap();
        TemporaryRoot(path)
    }

    pub fn path(&self) -> &Path {
        &self.0
    }

    pub fn join(&self, relative: &str) -> PathBuf {
        relative
            .split('/')
            .fold(self.0.clone(), |path, part| path.join(part))
    }
}

impl Drop for TemporaryRoot {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

thread_local! {
    static GENERATED: RefCell<HashMap<Vec<usize>, Rc<Vec<cedar_generate::OutputFile>>>> =
        RefCell::new(HashMap::new());
}

/// `generate(operations)`, computed once per set of operations in a test:
/// several assertions read different files of the same generation.
pub fn generated(operations: &[&'static Operation]) -> Rc<Vec<cedar_generate::OutputFile>> {
    let key = operations
        .iter()
        .map(|operation| *operation as *const Operation as usize)
        .collect();
    GENERATED.with(|cache| {
        cache
            .borrow_mut()
            .entry(key)
            .or_insert_with(|| Rc::new(cedar_generate::generate(operations).unwrap()))
            .clone()
    })
}
