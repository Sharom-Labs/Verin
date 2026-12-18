module
public import Verin.Verified.Checking.Gaussian
public import Verin.Verified.Poly.RationalReturn
import all Verin.Verified.Checking.Gaussian

/-! Arithmetic on returning paths. Unlike the Stage 1 success bounds, these
    lemmas can be composed at arbitrary depth without exponential budgets. -/
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer rational
open verin_checking.core.gaussian
namespace Verin.Verified.Checking
open Poly (Exec)
open Returned

def Canonical (x : Gaussian) := Normal x.real ∧ Normal x.imaginary

theorem passed {α β E F : Type} {x : Result (core.result.Result α E)}
    {k : core.result.Result α E → Result (core.result.Result β F)} {z : β}
    (h : Std.bind x k = ok (.Ok z)) (err : ∀ e, k (.Err e) ≠ ok (.Ok z)) :
    ∃ a, x = ok (.Ok a) ∧ k (.Ok a) = ok (.Ok z) := by
  obtain ⟨r,hr,h⟩ := splitBind h
  cases r with
  | Err e => exact (err e h).elim
  | Ok a => exact ⟨a,hr,h⟩

theorem addOk {x y z : Gaussian} (hx : Canonical x) (hy : Canonical y)
    (run : Exec) (h : Gaussian.add x y run = ok (.Ok z)) :
    Canonical z ∧ denote z = denote x + denote y := by
  simp [Gaussian.add,real_test _ hx.2,real_test _ hy.2,core.result.Result.Insts.CoreOpsTry.branch,real_mk] at h
  rw [← ite_and] at h
  split at h
  · rename_i both
    obtain ⟨r,hr,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,error.ArithmeticError.Insts.CoreConvertFromInterrupt.from])
    obtain ⟨nr,er⟩ := qSumHolds run _ _ r hx.1 hy.1 hr
    simp at h; subst z
    exact ⟨⟨nr,zero_normal.1⟩,by apply Complex.ext <;> simp [denote,er,zeroQ_v,both.1,both.2]⟩
  obtain ⟨r,hr,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,error.ArithmeticError.Insts.CoreConvertFromInterrupt.from])
  obtain ⟨nr,er⟩ := qSumHolds run _ _ r hx.1 hy.1 hr
  simp at h
  obtain ⟨i,hi,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,error.ArithmeticError.Insts.CoreConvertFromInterrupt.from])
  obtain ⟨ni,ei⟩ := qSumHolds run _ _ i hx.2 hy.2 hi
  simp at h; subst z
  exact ⟨⟨nr,ni⟩,by apply Complex.ext <;> simp [denote,er,ei]⟩

theorem mulOk {x y z : Gaussian} (hx : Canonical x) (hy : Canonical y)
    (run : Exec) (h : Gaussian.multiply x y run = ok (.Ok z)) :
    Canonical z ∧ denote z = denote x * denote y := by
  simp [Gaussian.multiply,real_test _ hx.2,real_test _ hy.2,core.result.Result.Insts.CoreOpsTry.branch,real_mk] at h
  rw [← ite_and] at h
  split at h
  · rename_i both
    obtain ⟨r,hr,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,error.ArithmeticError.Insts.CoreConvertFromInterrupt.from])
    obtain ⟨nr,er⟩ := qProductHolds run _ _ r hx.1 hy.1 hr
    simp at h; subst z
    exact ⟨⟨nr,zero_normal.1⟩,by apply Complex.ext <;> simp [denote,er,zeroQ_v,both.1,both.2]⟩
  obtain ⟨a,ha,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,error.ArithmeticError.Insts.CoreConvertFromInterrupt.from])
  obtain ⟨na,ea⟩ := qProductHolds run _ _ a hx.1 hy.1 ha
  simp at h
  obtain ⟨b,hb,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,error.ArithmeticError.Insts.CoreConvertFromInterrupt.from])
  obtain ⟨nb,eb⟩ := qProductHolds run _ _ b hx.2 hy.2 hb
  simp at h
  obtain ⟨r,hr,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,error.ArithmeticError.Insts.CoreConvertFromInterrupt.from])
  obtain ⟨nr,er⟩ := qDifferenceHolds run _ _ r na nb hr
  simp at h
  obtain ⟨c,hc,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,error.ArithmeticError.Insts.CoreConvertFromInterrupt.from])
  obtain ⟨nc,ec⟩ := qProductHolds run _ _ c hx.1 hy.2 hc
  simp at h
  obtain ⟨d,hd,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,error.ArithmeticError.Insts.CoreConvertFromInterrupt.from])
  obtain ⟨nd,ed⟩ := qProductHolds run _ _ d hx.2 hy.1 hd
  simp at h
  obtain ⟨i,hi,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,error.ArithmeticError.Insts.CoreConvertFromInterrupt.from])
  obtain ⟨ni,ei⟩ := qSumHolds run _ _ i nc nd hi
  simp at h
  subst z
  exact ⟨⟨nr,ni⟩,by apply Complex.ext <;> simp [denote,er,ei,ea,eb,ec,ed]⟩

theorem invOk {x z : Gaussian} (hx : Canonical x) (nz : denote x ≠ 0)
    (run : Exec) (h : Gaussian.reciprocal x run = ok (.Ok z)) :
    Canonical z ∧ denote z = (denote x)⁻¹ := by
  simp [Gaussian.reciprocal,core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨a,ha,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,error.ArithmeticError.Insts.CoreConvertFromInterrupt.from])
  obtain ⟨na,ea⟩ := qProductHolds run _ _ a hx.1 hx.1 ha
  simp at h
  obtain ⟨b,hb,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,error.ArithmeticError.Insts.CoreConvertFromInterrupt.from])
  obtain ⟨nb,eb⟩ := qProductHolds run _ _ b hx.2 hx.2 hb
  simp at h
  obtain ⟨s,hs,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,error.ArithmeticError.Insts.CoreConvertFromInterrupt.from])
  obtain ⟨ns,es⟩ := qSumHolds run _ _ s na nb hs
  simp at h
  have nzs : ratValue s ≠ 0 := by rw [es,ea,eb]; exact norm_ne x nz
  obtain ⟨r,hr,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  obtain ⟨nr,er⟩ := qDivideOk _ _ r hx.1 ns nzs run hr
  simp at h
  obtain ⟨t,ht,h⟩ := splitBind h
  obtain ⟨⟨nt,et⟩,_⟩ := post (rational_negate_spec _ hx.2) ht
  obtain ⟨i,hi,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  obtain ⟨ni,ei⟩ := qDivideOk _ _ i nt ns nzs run hi
  simp at h; subst z
  refine ⟨⟨nr,ni⟩,?_⟩
  rw [← conjDiv _ nz]
  apply Complex.ext <;> simp [denote,er,ei,et,es,ea,eb]
