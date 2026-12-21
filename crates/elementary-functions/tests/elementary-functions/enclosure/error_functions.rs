use super::*;

// Stored reference values from mpmath 1.3 at 160 digits.
const ERF: &str = concat!(
    "0.922900128256458230136523481197281140423601438702228329793668487",
    "592220056531201087475498002235876723151711318456304328054894118",
);
const NEGATIVE_ERFI: &str = concat!(
    "-2.669134288682375042514337772244237758133921758971865768319207159",
    "21064417598307645173300686134846983191425700050286816699765861",
);
const ERFC_NEGATIVE: &str = concat!(
    "1.922900128256458230136523481197281140423601438702228329793668487",
    "59222005653120108747549800223587672315171131845630432805489412",
);
const ERFC_FOUR: &str = concat!(
    "0.000000015417257900280018852159673486884048572145253589191168342",
    "9049942130410268112540727650134561805817885934790248590709545010199443",
);

#[test]
fn wide_error_function_enclosures_on_the_axes_contain_references() {
    with_ctx(|ctx| {
        for (function, x, y, components) in [
            ("error_function", "1.25", "0", (ERF, "0")),
            ("error_function", "0", "-1.25", ("0", NEGATIVE_ERFI)),
            ("imaginary_error_function", "0", "1.25", ("0", ERF)),
            (
                "complementary_error_function",
                "-1.25",
                "0",
                (ERFC_NEGATIVE, "0"),
            ),
            ("complementary_error_function", "4", "0", (ERFC_FOUR, "0")),
        ] {
            let z = Region::exact(ctx, &decimal(x), &decimal(y));
            check(ctx, function, &[z], 352, components);
        }
        Ok(())
    });
}
