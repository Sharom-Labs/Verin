module
public import Cedar.Verified.Range
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic magnitude.multiplication
namespace Cedar.Verified

theorem low_le (xs : List U64) (i : Nat) : low xs i ≤ mag xs := by
  by_cases h : xs.length ≤ i
  · exact (low_extra xs i h).le
  suffices ∀ n ≥ i, low xs i ≤ low xs n from this _ (by omega)
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [low]; omega

theorem shift_fit (xs : List U64) (hn : normalized xs) (n s : Nat)
    (hs : s ≤ n) (fit : mag xs * weight s < weight n) : xs.length + s ≤ n := by
  have h : mag xs < weight (n-s) := by
    by_contra! he
    have e := Nat.mul_le_mul_right (weight s) he
    rw [← weight_add,Nat.sub_add_cancel hs] at e
    omega
  have := length_bound hn h; omega

/-- Given the final sum fits, a live carry cannot reach the end. Thus the
    extracted push branch is unreachable on all recursive call sites. -/
theorem accumulate (v : Words) (a : View) (s : Usize) (hn : normalized a.val)
    (hs : s.val ≤ v.val.length) (fit : mag v.val + mag a.val * weight s.val < weight v.val.length) :
    add_into v a s ⦃ u => u.val.length = v.val.length ∧
      mag u.val = mag v.val + mag a.val * weight s.val ⦄ := by
  have size := v.property
  have width := shift_fit a.val hn _ _ hs (by omega)
  unfold add_into add_into_loop
  apply loop.spec_decr_nat (fun (_,_,i) => v.val.length - i.val) (fun (w,c,i) =>
    s.val + i.val ≤ v.val.length ∧ w.val.length = v.val.length ∧ c.val ≤ 1 ∧
    mag w.val + c.val * weight (s.val+i.val) = mag v.val + low a.val i.val * weight s.val)
  · rintro ⟨w,c,i⟩ ⟨hi,len,hc,e⟩
    have live : c ≠ 0#u128 → s.val + i.val < v.val.length := by
      intro nz
      have one : c.val = 1 := by scalar_tac
      have := Nat.mul_le_mul_right (weight s.val) (low_le a.val i.val)
      by_contra! he
      rw [one,Nat.one_mul,show s.val + i.val = v.val.length by omega] at e
      omega
    simp only [add_into_loop.body]
    split <;> [skip; split]
    rotate_left 2
    ·
        have eq : c.val = 0 := by scalar_tac
        rw [eq,Nat.zero_mul,Nat.add_zero,low_extra _ _ (by scalar_tac)] at e
        simp only [spec_ok]; exact ⟨len,e⟩
    all_goals
      have active : i.val < a.val.length ∨ c ≠ 0#u128 := by scalar_tac
      have lt : s.val + i.val < v.val.length := active.elim (fun _ => by omega) live
      step as ⟨j,hj⟩
      rw [ite_eq_right (show j ≠ w.len by scalar_tac)]
      step as ⟨x,hx⟩
      step as ⟨y,hy⟩
      step as ⟨z,hz⟩
    focus
      step as ⟨a',ha⟩
      step as ⟨b',hb⟩
      step as ⟨t,ht⟩
      have sum : t.val = x.val + c.val + (a.val[i.val]?.getD 0#u64).val := by
        simp [show i.val < a.val.length by scalar_tac]; scalar_tac
    rotate_left
    focus
      have sum : z.val = x.val + c.val + (a.val[i.val]?.getD 0#u64).val := by
        simp [List.getElem?_eq_none (show a.val.length ≤ i.val by scalar_tac)]; scalar_tac
    all_goals
      step as ⟨_,back,_,hb'⟩
      step as ⟨d,hd⟩
      step as ⟨k,hk⟩
      step as ⟨l,hl⟩
      rw [Nat.shiftRight_eq_div_pow] at hk
      have digit : d.val + k.val * 2^64 = x.val + c.val + (a.val[i.val]?.getD 0#u64).val := by scalar_tac
      simp [hb',len]
      refine ⟨by omega,by scalar_tac,?_,by omega⟩
      have changed := mag_set w.val j.val d (by omega)
      rw [← hx,hj] at changed
      have mul := congrArg (fun m => m * weight (s.val+i.val)) digit
      have next : weight (s.val+l.val) = 2^64 * weight (s.val+i.val) := by
        rw [show s.val+l.val = 1+(s.val+i.val) by omega,weight_add]; rfl
      rw [hj,next,← Nat.mul_assoc k.val,hl,low,Nat.add_mul, Nat.mul_assoc _ (2^(64*i.val)),
          Nat.mul_comm (2^(64*i.val)),show weight s.val * 2^(64*i.val) = weight (s.val+i.val) from (weight_add _ _).symm]
      simp only [Nat.add_mul] at mul
      unfold weight at mul e ⊢
      omega
  · simp [hs,low]

end Cedar.Verified
