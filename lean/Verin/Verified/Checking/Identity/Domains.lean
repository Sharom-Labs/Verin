module
public import Verin.Verified.Checking.Identity.Powers

/-! Zero-set inclusion by a positive-power divisibility witness. The map may
    specialize every variable independently; no reality hypothesis on atoms. -/
@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.identity
open verin_polynomials.multivariate
namespace Verin.Verified.Checking.Identity
open Poly (Exec)
open Poly.Multivariate Returned
variable {n : ℕ} {o : Order} {run : Exec}
variable {a b c d z : GaussianPolynomial}

abbrev Guards := Aeneas.Std.Slice Obstruction

def WellFormed (n : ℕ) (o : Order) (s : Guards) :=
  ∀ p ∈ s.val, Valid n o p.polynomial

def Avoids (φ : GPoly n →+* ℂ) (s : Guards) :=
  ∀ p ∈ s.val, φ (poly n p.polynomial) ≠ 0

variable {φ : GPoly n →+* ℂ} {s t : Guards}

private theorem increment {i j : Usize} (h : (i + 1#usize : Result Usize) = ok j) :
    j.val = i.val + 1 := by
  have e := UScalar.add_equiv i 1#usize
  rw [h] at e; simpa using e.2.1

private theorem productNonzero (hs : WellFormed n o s) (safe : Avoids φ s)
    (h : verin_checking.core.identity.product s run = ok (.Ok z)) : Valid n o z ∧ φ (poly n z) ≠ 0 := by
  simp only [verin_checking.core.identity.product,core.slice.Slice.is_empty,Slice.length,decide_eq_true_eq,List.length_eq_zero_iff,bind_ok] at h
  split at h
  · simp at h
  rename_i ne
  have first : (0#usize).val < s.val.length := by simpa using List.length_pos_of_ne_nil ne
  simp only [sliceGet s _ first,bind_ok,pairClone,product_loop] at h
  refine loopOk (fun x : GaussianPolynomial × Usize => product_loop.body s run x.1 x.2)
    (fun (v,_) r => r = .Ok z → Valid n o v → φ (poly n v) ≠ 0 → Valid n o z ∧ φ (poly n z) ≠ 0)
    ?_ ?_ (_,1#usize) (.Ok z) h rfl (hs _ (List.getElem_mem first)) (safe _ (List.getElem_mem first))
  · rintro ⟨v,i⟩ _ body rfl hv nz
    simp only [product_loop.body] at body
    split at body
    · obtain ⟨_,_,body⟩ := splitBind body
      obtain ⟨r,_,body⟩ := splitBind body
      cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at body
      obtain ⟨_,_,body⟩ := splitBind body; simp at body
    · simp at body; subst z; exact ⟨hv,nz⟩
  · rintro ⟨v,i⟩ ⟨w,j⟩ _ body ih rfl hv nz
    simp only [product_loop.body] at body
    split at body
    · have lt : i.val < s.val.length := by scalar_tac
      simp only [sliceGet s i lt,bind_ok] at body
      obtain ⟨r,hr,body⟩ := splitBind body
      cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at body
      obtain ⟨_,_,body⟩ := splitBind body
      simp at body; obtain ⟨rfl,rfl⟩ := body
      have m := multiply hv (hs _ (List.getElem_mem lt)) hr
      apply ih rfl m.1; rw [m.2,map_mul]; exact mul_ne_zero nz (safe _ (List.getElem_mem lt))
    · simp at body

private theorem witnessNonzero {p : Obstruction} (hp : Valid n o p.polynomial)
    (ha : Valid n o a) (nz : φ (poly n a) ≠ 0) (h : witness p a run = ok (.Ok ())) :
    φ (poly n p.polynomial) ≠ 0 := by
  simp only [witness,core.result.Result.Insts.CoreOpsTry.branch] at h
  pair_return u,hu from h
  pair_return v,hv from h
  have power := (positivePower ha hu).2
  have eq := (divideExact power.1 hp hv).2.2
  rw [power.2] at eq
  have hn := pow_ne_zero p.exponent.val nz
  rw [← map_pow,eq,map_mul] at hn
  exact right_ne_zero_of_mul hn

/-- If no factor on the right vanishes, no factor on the left vanishes. -/
theorem vanishTogether (hs : WellFormed n o s) (ht : WellFormed n o t)
    (h : vanish_together s t run = ok (.Ok true)) (safe : Avoids φ t) : Avoids φ s := by
  simp only [vanish_together,core.slice.Slice.is_empty,Slice.length,decide_eq_true_eq,List.length_eq_zero_iff,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch] at h
  split at h
  · rename_i e; simp [Avoids,e]
  pair_return base,hb from h
  obtain ⟨vb,nz⟩ := productNonzero ht safe hb
  intro p mem
  obtain ⟨k,lt,rfl⟩ := List.getElem_of_mem mem
  unfold vanish_together_loop at h
  refine loopOk (vanish_together_loop.body s run base)
    (fun i r => r = .Ok true → i.val ≤ k → φ (poly n s.val[k].polynomial) ≠ 0)
    ?_ ?_ _ _ h rfl (by simp)
  · rintro i _ body rfl bound
    simp only [vanish_together_loop.body] at body
    have inside : i < s.len := by scalar_tac
    rw [ite_eq_left inside] at body
    obtain ⟨_,_,body⟩ := splitBind body
    obtain ⟨r,_,body⟩ := splitBind body
    cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at body
    obtain ⟨_,_,body⟩ := splitBind body; simp at body
  · rintro i j _ body ih rfl bound
    have inside : i < s.len := by scalar_tac
    have ilt : i.val < s.val.length := by omega
    simp only [vanish_together_loop.body,ite_eq_left inside,sliceGet s i ilt,bind_ok] at body
    obtain ⟨r,hr,body⟩ := splitBind body
    cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at body
    obtain ⟨u,hu,body⟩ := splitBind body
    simp at body; subst j
    rcases bound.eq_or_lt with eq | less
    · subst k; exact witnessNonzero (hs _ (List.getElem_mem ilt)) vb nz hr
    · exact ih rfl (by rw [increment hu]; omega)
