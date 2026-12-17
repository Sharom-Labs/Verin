module
public import Cedar.Verified.Poly.ModProduct
@[expose] public section
open Aeneas Std Result WP Polynomial cedar_polynomials univariate
namespace Cedar.Verified.Poly

-- These early exits precede any workspace allocation or Run.check.
theorem zRejectZero (a b : ZP) (run : Exec) (t : trimmed value b.coefficients.val) (z : zVal b = 0) :
    integer.division.IntegerPolynomial.divide_with_remainder a b run ⦃ out => out = .Err .DivisionByZero ⦄ ∧
    integer.division.IntegerPolynomial.pseudo_divide a b run ⦃ out => out = .Err .DivisionByZero ⦄ := by
  unfold integer.division.IntegerPolynomial.divide_with_remainder integer.division.long_division
    integer.division.IntegerPolynomial.pseudo_divide
  constructor <;> apply spec_bind (zDegree b t) <;> rintro (_|d) h
  all_goals solve | simp | simp [z] at h

theorem qRejectZero (a b : QP) (run : Exec) (t : trimmed ratValue b.coefficients.val) (z : qVal b = 0) :
    rational.division.RationalPolynomial.divide_with_remainder a b run ⦃ out => out = .Err .DivisionByZero ⦄ := by
  unfold rational.division.RationalPolynomial.divide_with_remainder
  apply spec_bind (qDegree b t); rintro (_|d) h
  · simp
  · simp [z] at h

theorem differentModuli (x y : MP) (run : Exec) (ne : x.modulus.value ≠ y.modulus.value) :
    modular.arithmetic.ModularPolynomial.add x y ⦃ out => out = .Err .DifferentModuli ⦄ ∧
    modular.arithmetic.ModularPolynomial.multiply x y run ⦃ out => out = .Err .DifferentModuli ⦄ := by
  simp [modular.arithmetic.ModularPolynomial.add,modular.arithmetic.ModularPolynomial.multiply,
    modular.arithmetic.ModularPolynomial.check_modulus,cedar_number_theory.modular.Modulus.Insts.CoreCmpPartialEqModulus.eq,
    ne,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end Cedar.Verified.Poly
