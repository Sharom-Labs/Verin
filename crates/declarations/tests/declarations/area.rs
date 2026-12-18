use verin_declarations::Area;

#[test]
fn every_area_is_listed_once() {
    let _test = verin_test_support::start();
    let mut names: Vec<String> = Area::ALL.iter().map(|area| area.module_name()).collect();
    let count = names.len();
    names.sort();
    names.dedup();
    assert_eq!(names.len(), count);
}

#[test]
fn names_follow_the_crate_names() {
    let _test = verin_test_support::start();
    assert_eq!(
        Area::ElementaryFunctions.crate_name(),
        "verin-elementary-functions"
    );
    assert_eq!(
        Area::ElementaryFunctions.module_name(),
        "elementary_functions"
    );
    assert_eq!(Area::Simplification.crate_suffix(), "simplification");
}
