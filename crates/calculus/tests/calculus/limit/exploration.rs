use cedar::*;

use super::*;

#[test]
fn explore() {
    let cases: &[(&[(&str, &str)], &str, &str, LimitSide)] = &[
        (&[], "exp(-x)", "infinity", LimitSide::Both),
        (&[], "sqrt(x)", "0", LimitSide::Right),
        (&[], "x**x", "0", LimitSide::Right),
        (&[], "exp(-1/x)", "0", LimitSide::Right),
        (&[], "exp(-1/x)", "0", LimitSide::Left),
        (&[], "exp(x)/x**5", "infinity", LimitSide::Both),
        (&[("a", "Reals")], "exp(a*x)", "infinity", LimitSide::Both),
        (&[("a", "Reals")], "x**a", "0", LimitSide::Right),
        (
            &[],
            "exp(x)*(exp(1/x - exp(-x)) - exp(1/x))",
            "infinity",
            LimitSide::Both,
        ),
        (&[], "(3**x + 5**x)**(1/x)", "infinity", LimitSide::Both),
    ];
    for (symbols, input, to, side) in cases {
        let got = std::panic::catch_unwind(|| limit_declared(symbols, input, to, *side));
        eprintln!("{input} at {to} {side:?}: {got:?}");
    }
}
