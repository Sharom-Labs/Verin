use verin_algebraic_functions::{RationalField, polynomial, residues};
use verin_execution::Run;

use crate::support::{curve, equation, p, rational};

#[test]
fn residues_above_two_points() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // dx/(x z) with z² = x² + 4: 1/(x z) = z/(x (x² + 4)), with residues
    // ±1/2 above x = 0 and none at the branch points.
    let (field, _) = curve(&k, &equation(&k, 2, 1, &[(1, &[4, 0, 1])]));
    let differential = field
        .element(field.basis_coordinates(1), p(&k, &[0, 4, 0, 1]))
        .unwrap();
    let found = residues::poles(&field, &differential, p(&k, &[0, 1])).unwrap();
    let expected = polynomial::scale(&k, &p(&k, &[-1, 0, 4]), &rational(1, 4, &k)).unwrap();
    assert_eq!(found.minimal_polynomial, expected);
    // z vanishes at the branch points, so its value there is nilpotent.
    let found = residues::poles(&field, &differential, p(&k, &[4, 0, 1])).unwrap();
    assert_eq!(found.minimal_polynomial, p(&k, &[0, 0, 1]));
    for sign in [-1, 1] {
        let divisor = residues::residue_divisor(
            &field,
            &differential,
            &p(&k, &[0, 1]),
            &rational(sign, 2, &k),
        )
        .unwrap();
        assert_eq!(divisor.degree(), 1);
    }
}

#[test]
fn a_residue_divisor_counts_ramification() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // dx/x on z² = x (x + 1): one place above 0, of index 2.
    let (field, _) = curve(&k, &equation(&k, 2, 1, &[(1, &[0, 1, 1])]));
    let differential = field
        .element(field.basis_coordinates(0), p(&k, &[0, 1]))
        .unwrap();
    let divisor =
        residues::residue_divisor(&field, &differential, &p(&k, &[0, 1]), &rational(1, 1, &k))
            .unwrap();
    assert_eq!(divisor, field.ideal_modulo(&p(&k, &[0, 1]), &[]).unwrap());
    assert_eq!(divisor.degree(), 2);
}
