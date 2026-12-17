module
public import Cedar.Verified.Ball.Newton
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer dyadic scaled rounding
namespace Cedar.Verified.Enclosure

theorem ceil_half (b : U64) : core.num.U64.div_ceil b 2#u64
    ⦃ i => i.val = (b.val+1)/2 ⦄ := by
  simp [core.num.U64.div_ceil,UScalar.div_ceil,Nat.ceilDiv_eq_add_pred_div]

theorem root_words (a : View) (na : normalized a.val) (pa : 0 < mag a.val)
    (L : Nat) (lp : 1 ≤ L) (lim : L ≤ limit) (n : Nat) (ln : n ≤ 8*L) (fa : mag a.val < 2^n) (run : Exec) (hr : ready (some run)) :
    magnitude.square_root.floor_square_root a run ⦃ RootResult (mag a.val) ⦄ := by
  have sz := space; have := limit_eq.le
  have fit := length_bound (n := L) na (fa.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have ne : a.val ≠ [] := by intro e; simp [mag,e,low] at pa
  simp [magnitude.square_root.floor_square_root,core.slice.Slice.is_empty,ne]
  apply spec_bind (magnitude_length a na (by unfold workspace; omega)); intro b hb
  have bl := hb.le fa
  step as ⟨s,hs⟩
  have es : s.val = [1#u64] := by simp [hs]
  apply spec_bind (ceil_half b); intro i hi
  apply spec_bind (left_words s (by simp [es,normalized]) i (by rw [es]; simp; omega))
  rintro r ⟨nr,er⟩; rw [show mag s.val = 1 by simp [es,mag,low],one_mul] at er
  apply newton a na pa (by omega) r nr _ (Nat.le_trans _ lim) run hr
  · apply Nat.le_of_lt; rw [Nat.sqrt_lt,er,← pow_add]
    exact hb.1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · apply length_bound nr; rw [er,weight]; exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem floor_root (x : Integer) (hx : valid x) (px : 0 < value x)
    (fx : (value x).natAbs < 2^(8*limit)) (run : Exec) (hr : ready (some run)) :
    bits.Integer.floor_square_root x run ⦃ out => ∃ q b, out = .Ok (q,b) ∧ valid q ∧
      value q = ((value x).natAbs.sqrt : ℤ) ∧ (b = true ↔ value q * value q = value x) ⦄ := by
  have l := bits_le hx fx; have := space
  unfold bits.Integer.floor_square_root
  apply spec_bind (words_spec x hx (has_room (by omega))); rintro ⟨a,_⟩ ⟨na,_,e⟩; simp only at na e
  apply spec_bind (root_words a na (by omega) limit (by rw [limit_eq]; decide) le_rfl (8*limit) le_rfl (by rwa [e]) run hr)
  rintro _ ⟨w,b,rfl,nw,ew,eb⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  apply spec_bind (pack false w nw); rintro q ⟨hq,eq⟩
  simp only [spec_ok]; refine ⟨_,_,rfl,hq,by simp [eq,ew,e],?_⟩
  rw [eb,eq,e]; simp only [Bool.false_eq_true,ite_false]
  rw [← Int.natCast_mul,← Int.natCast_inj (m := mag w.val * mag w.val),Int.natCast_natAbs,abs_of_pos px]
end Cedar.Verified.Enclosure
