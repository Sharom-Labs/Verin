module
public import Cedar.Verified.Checking.Identity.Division

@[expose] public noncomputable section
open Aeneas Std Result cedar_checking.core.identity
open cedar_polynomials.multivariate
namespace Cedar.Verified.Checking.Identity
open Poly (Exec)
open Poly.Multivariate Returned
variable {n : ℕ} {o : Order} {run : Exec}
variable {a b c d z : GaussianPolynomial}
open GaussianPolynomial

private theorem powerLoop (ha : Valid n o a) {k i : U64}
    (hb : Represents n o b (poly n a ^ i.val)) (le : i.val ≤ k.val)
    (h : positive_power_loop a k run b i = ok (.Ok z)) :
    Represents n o z (poly n a ^ k.val) := by
  unfold positive_power_loop at h
  refine loopOk (fun (v,j) => positive_power_loop.body a k run v j)
    (fun (v,j) r => r = .Ok z → Represents n o v (poly n a ^ j.val) → j.val ≤ k.val →
      Represents n o z (poly n a ^ k.val)) ?_ ?_ (b,i) _ h rfl hb le
  · rintro ⟨v,j⟩ _ body rfl hv bound
    simp only [positive_power_loop.body] at body
    split at body
    · obtain ⟨r,_,body⟩ := splitBind body
      cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at body
      obtain ⟨_,_,body⟩ := splitBind body; simp at body
    · have eq : j.val = k.val := by scalar_tac
      simp at body; subst z; rwa [← eq]
  · rintro ⟨v,j⟩ ⟨w,l⟩ _ body ih rfl hv bound
    simp only [positive_power_loop.body] at body
    split at body
    · obtain ⟨r,hr,body⟩ := splitBind body
      cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at body
      obtain ⟨u,hu,body⟩ := splitBind body
      simp at body; obtain ⟨rfl,rfl⟩ := body
      have e := UScalar.add_equiv j 1#u64
      rw [hu] at e
      have inc : u.val = j.val + 1 := by simpa using e.2.1
      apply ih rfl _ (by scalar_tac)
      rw [inc,pow_succ,← hv.2]; exact multiply hv.1 ha hr
    · simp at body

theorem positivePower (ha : Valid n o a) {k : U64}
    (h : positive_power a k run = ok (.Ok z)) :
    0 < k.val ∧ Represents n o z (poly n a ^ k.val) := by
  simp only [positive_power,pairClone,bind_ok] at h
  split at h
  · simp at h
  split at h
  · simp at h
  have pos : 0 < k.val := by scalar_tac
  exact ⟨pos,powerLoop ha ⟨ha,by simp⟩ (by scalar_tac) h⟩
