use verin_generate::generate;

use crate::support::*;

fn python(operations: &[&'static verin_declarations::Operation], file_name: &str) -> String {
    file(
        &generate(operations).unwrap(),
        &format!("crates/python/python/verin/_operations/{file_name}"),
    )
    .to_owned()
}

#[test]
fn methods_call_the_one_native_entry_point_with_every_argument() {
    let _test = verin_test_support::start();
    let printing = python(&declared(["to_text"]), "printing.py");
    assert!(printing.contains("class PrintingMethods:"));
    assert!(printing.contains(
        "    def to_text(self, form: Literal[\"pretty\", \"latex\", \"code\", \"pretty_ascii\"] | None = None, *, budget: timedelta | dict[str, int | timedelta] | None = None) -> str | Expression:"
    ));
    assert!(
        printing.contains("        return _verin.call(\"to_text\", self, form, budget=budget)")
    );
}

#[test]
fn static_methods_and_keyword_only_options() {
    let _test = verin_test_support::start();
    let parsing = python(&declared(["parse"]), "parsing.py");
    assert!(parsing.contains(
        "    @staticmethod\n    def parse(text: str, *, hold: bool = False, budget: timedelta | dict[str, int | timedelta] | None = None) -> Expression:"
    ));
    assert!(parsing.contains("return _verin.call(\"parse\", text, hold, budget=budget)"));
}

#[test]
fn docstrings_carry_the_documentation() {
    let _test = verin_test_support::start();
    let parsing = python(&declared(["parse"]), "parsing.py");
    assert!(
        parsing.contains(
            "\"\"\"Reads math text into an expression, resolving names in the workspace.\n"
        )
    );
    assert!(parsing.contains("            hold: Keeps the expression exactly as written.\n"));
}

#[test]
fn stubs_have_the_same_signatures_without_bodies() {
    let _test = verin_test_support::start();
    let stub = python(&declared(["equal_to"]), "conditions.pyi");
    assert!(stub.contains("from verin import Condition, Expression"));
    assert!(stub.contains("    def equal_to(self, other: Expression, *, budget: timedelta | dict[str, int | timedelta] | None = None) -> Condition | Expression: ..."));
    assert!(!stub.contains("_verin"));
}

#[test]
fn free_functions_are_module_level() {
    let _test = verin_test_support::start();
    let algebra = python(&[&RICH], "algebra.py");
    assert!(algebra.contains(
        "\ndef sample_rich(text: str, variables: list[Expression], flag: bool, method: Literal[\"fast\", \"careful_search\"] = \"fast\", limit: Expression | None = None, *, names: list[str] | None = None, label: str = \"plain\", budget: timedelta | dict[str, int | timedelta] | None = None) -> list[Condition] | Expression:"
    ));
    assert!(algebra.contains(
        "return _verin.call(\"sample.rich\", text, variables, flag, method, limit, names, label, budget=budget)"
    ));
    assert!(algebra.contains("__all__ = [\"sample_rich\"]"));
}

#[test]
fn condition_methods_get_their_own_mixin() {
    let _test = verin_test_support::start();
    let conditions = python(&[&DEFERRED], "conditions.py");
    assert!(conditions.contains("class ConditionsConditionMethods:"));
    assert!(conditions.contains("CONDITION_METHODS = (ConditionsConditionMethods,)"));
    assert!(conditions.contains("EXPRESSION_METHODS = ()"));
}

#[test]
fn the_package_gathers_mixins_by_area() {
    let _test = verin_test_support::start();
    let package = python(&declared(["simplify"]), "__init__.py");
    assert!(package.contains("from . import simplification\n"));
    assert!(package.contains("    *simplification.EXPRESSION_METHODS,\n"));
    assert!(package.contains("    *simplification.CONDITION_METHODS,\n"));
}
