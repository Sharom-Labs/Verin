module

public import Cedar.Rules.RootIsolation

/-! Counterexamples for root isolation: a sign change alone proves a root
    exists, never that it is the only one; `isolatedRoot` needs the count
    bound as well. -/
public section
namespace Cedar.MustFail
open Polynomial

/-- `x³ - x` changes sign on `(-2, 2)` but has the three roots `-1, 0, 1`
    there: a sign change does not isolate a root. -/
theorem signChangeNotIsolating : ¬ ∀ (p : ℝ[X]) (a b : ℝ), a ≤ b →
    p.eval a * p.eval b < 0 → ∃! x, x ∈ Set.Ioo a b ∧ p.eval x = 0 := by
  intro h
  obtain ⟨x, _, unique⟩ := h (X ^ 3 - X) (-2) 2 (by norm_num) (by simp; norm_num)
  have zero := unique 0 ⟨by norm_num, by simp⟩
  have one := unique 1 ⟨by norm_num, by simp⟩
  have : (0 : ℝ) = 1 := zero.trans one.symm
  norm_num at this

/-- At a repeated left endpoint the whole chain can vanish even though
there is another root to the right. Ordinary variations would miss it. -/
theorem sturmRawAtMultiple :
    ∃ p : ℝ[X], p ≠ 0 ∧
      Cedar.Theory.Sturm.variations p (derivative p) 0 - Cedar.Theory.Sturm.variations p (derivative p) 2 ≠
        (p.roots.toFinset.filter (fun x => 0 < x ∧ x ≤ 2)).card := by
  let p : ℝ[X] := X^2 * (X-1)
  have hp : p ≠ 0 := by intro e; have h := congrArg (eval 2) e; norm_num [p] at h
  have m : (1 : ℝ) ∈ p.roots.toFinset.filter (fun x => 0 < x ∧ x ≤ 2) := by
    rw [Finset.mem_filter,Multiset.mem_toFinset,mem_roots hp,IsRoot.def]; norm_num [p]
  have z : Cedar.Theory.Sturm.variations p (derivative p) 0 = 0 := by
    have a : p.eval 0 = 0 := by simp [p]
    have b : (derivative p).eval 0 = 0 := by simp [p,derivative_pow]
    have e := List.map_congr_left (l := sturmSeq p (derivative p)) (f := eval 0) (g := fun _ => 0)
      (fun _ h => Cedar.Rules.sturmCommonRoot a b h)
    unfold Cedar.Theory.Sturm.variations; rw [e]
    generalize sturmSeq p (derivative p) = l
    induction l <;> simp_all only [List.map_cons,List.signVariations_zero_cons,List.map_nil,List.signVariations_nil]
  exact ⟨p,hp,by rw [z,Nat.zero_sub]; exact (Finset.card_pos.mpr ⟨_,m⟩).ne⟩
end Cedar.MustFail
