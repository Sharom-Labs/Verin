module
public import Cedar.Verified.Exp.Taylor
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Exp
open Enclosure

abbrev S := limbs.SignedSum

def Sized (n : Nat) (s : S) := count s.positive = n ∧ count s.negative = n

def difference (s : S) : ℤ := number s.positive - (number s.negative:ℤ)

theorem init (n : Usize) : limbs.SignedSum.new n ⦃ s => Sized n.val s ∧ difference s = 0 ⦄ := by
  unfold limbs.SignedSum.new; apply spec_bind (empty n); rintro a ⟨l,_⟩; simp [Sized,difference,l]

theorem accumulate (s : S) (a : M) (b : Bool) {n} (hs : Sized n s) (ha : count a = n) :
    limbs.SignedSum.add s a b ⦃ p => p.1 = .Ok () → Sized n p.2 ∧
      difference p.2 = difference s + signed b (number a) ⦄ := by
  unfold limbs.SignedSum.add; obtain ⟨hp,hn⟩ := hs; split
  · subst b; apply spec_bind (add_spec _ _ (hn.trans ha.symm)); rintro ⟨r,z⟩ h
    apply (spec_ok _).mpr; intro ok; obtain ⟨l,e⟩ := h ok; dsimp only at l e; simp [Sized,difference,signed,hp,l,ha,e]; ring
  · have z : b = false := by simp_all
    subst b; apply spec_bind (add_spec _ _ (hp.trans ha.symm)); rintro ⟨r,z⟩ h
    apply (spec_ok _).mpr; intro ok; obtain ⟨l,e⟩ := h ok; dsimp only at l e; simp [Sized,difference,signed,hn,l,ha,e]; ring

theorem room_mag {a : M} {v : Integer} (h : count a < Usize.max) (hv : valid v) (e : value v = number a) : room v := by
  apply has_room; apply Nat.lt_of_le_of_lt _ h
  apply limbs_le hv; rw [e,Int.natAbs_natCast]; exact mag_bound _

theorem total (s : S) {n} (hs : Sized n s) (small : n < Usize.max) : limbs.SignedSum.to_integer s
    ⦃ v => valid v ∧ value v = difference s ∧ room v ⦄ := by
  unfold limbs.SignedSum.to_integer
  apply spec_bind (to_int _); rintro p ⟨hp,ep⟩; apply spec_bind (to_int _); rintro m ⟨hm,em⟩
  apply spec_mono (integer_subtract_spec p m hp hm (room_mag (hs.1.trans_lt small) hp ep) (room_mag (hs.2.trans_lt small) hm em))
  rintro v ⟨hv,e⟩; rw [ep,em] at e; refine ⟨hv,e,has_room (Nat.lt_of_le_of_lt (limbs_le hv ?_) small)⟩
  have a := mag_bound (digits s.positive); have b := mag_bound (digits s.negative)
  change number s.positive < weight (count s.positive) at a
  change number s.negative < weight (count s.negative) at b
  rw [hs.1] at a; rw [hs.2] at b; unfold weight at *; omega

theorem sign_term (u : ℝ) (n w a : Nat) (neg b : Bool) (hn : neg = decide (u < 0))
    (hb : b = (neg && decide (n%2 = 1))) (e : |(a:ℝ)-2^w*(|u|^n/n.factorial)| ≤ 2) :
    |(signed b a:ℝ)-2^w*(u^n/n.factorial)| ≤ 2 := by
  rw [cast_signed,hb,hn]; by_cases h : u < 0
  · rw [abs_of_neg h] at e
    rcases Nat.even_or_odd n with p|p
    · rw [p.neg_pow] at e; simpa [Enclosure.orient,h,Nat.even_iff.mp p] using e
    · rw [p.neg_pow,neg_div,mul_neg,sub_neg_eq_add] at e
      simp [Enclosure.orient,h,Nat.odd_iff.mp p]; rw [neg_sub_left,abs_neg,add_comm]; exact e
  · rw [abs_of_nonneg (le_of_not_gt h)] at e; simpa [Enclosure.orient,h] using e
end Cedar.Verified.Exp
