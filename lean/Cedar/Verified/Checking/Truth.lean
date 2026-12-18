module
public import Cedar.Verified.Checking.Semantics
import all Cedar.Verified.Checking.Gaussian
public section
open Aeneas Std Result WP cedar_arithmetic integer rational
open cedar_checking.core.gaussian cedar_checking.core.closed
namespace Cedar.Verified.Checking
open scoped ComplexOrder
open Poly (Exec)
open Returned

theorem equalOk {x y : Gaussian} (hx : Canonical x) (hy : Canonical y) :
    Gaussian.Insts.CoreCmpPartialEqGaussian.eq x y ⦃ b => b = true ↔ denote x = denote y ⦄ := by
  have eq : denote x = denote y ↔ ratValue x.real = ratValue y.real ∧
      ratValue x.imaginary = ratValue y.imaginary := by
    rw [Complex.ext_iff]; simp [denote]
  unfold Gaussian.Insts.CoreCmpPartialEqGaussian.eq
  apply spec_bind (rational_eq_spec _ _ hx.1 hy.1)
  intro b hb
  cases b
  · simp [eq,← hb]
  · simp only [ite_true,eq,hb.mp rfl,true_and]
    exact rational_eq_spec _ _ hx.2 hy.2

theorem truth_sound (r : Comparison) {x y : Gaussian} (hx : Canonical x) (hy : Canonical y)
    (run : Exec) {z} (h : truth r x y run = ok (.Ok z)) :
    Sound (.test (relation r (denote x) (denote y))) z := by
  cases r
  · simp only [truth] at h
    obtain ⟨b,hb,h⟩ := splitBind h
    simp at h; subst z
    simp [Sound,relation,Translation.relation,post (equalOk hx hy) hb]
  · simp only [truth] at h
    obtain ⟨b,hb,h⟩ := splitBind h
    simp at h; subst z
    simp [Sound,relation,Translation.relation,Ne,← post (equalOk hx hy) hb]
  all_goals
    simp only [truth,real_test x hx.2,real_test y hy.2,bind_ok,decide_eq_true_eq,
      core.result.Result.Insts.CoreOpsTry.branch] at h
    split at h
    case isFalse => simp at h; subst z; trivial
    split at h
    case isFalse => simp at h; subst z; trivial
    rename_i xr yr
    obtain ⟨v,hv,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      error.ArithmeticError.Insts.CoreConvertFromInterrupt.from])
    obtain ⟨nv,ev⟩ := qDifferenceHolds run _ _ v hx.1 hy.1 hv
    simp [Rational.impl.numerator,ratNeg _ nv,isZero _ nv,ev,sub_neg,sub_eq_zero] at h
    rw [real_cast x xr,real_cast y yr]
    simp [relation,Translation.relation,← Complex.ofReal_ratCast]
  · subst z; simp [Sound]
  · split at h
    · rename_i lt; simp at h; subst z; simp [Sound,lt.le]
    · rename_i nlt; simp at h; subst z; simp [Sound,_root_.le_iff_lt_or_eq,nlt]
