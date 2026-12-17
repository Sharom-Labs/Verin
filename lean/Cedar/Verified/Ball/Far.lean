module
public import Cedar.Verified.Ball.Align
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer dyadic scaled rounding
namespace Cedar.Verified.Enclosure

/-- The far-operand branch replaces a nonzero displacement of size < 2u
    by ±u. The integer part at spacing u is then odd, so even a negative
    tail remains strictly inside the same half-cell. -/
theorem surrogate (m w : ℤ) (p : Nat) (e : ℤ) (b : ℝ)
    (large : 2^(p+1) ≤ w.natAbs) (nz : b ≠ 0) (small : |b| < 2*unit e)
    (eq : m = 2*w + if b < 0 then -1 else 1) :
    Input m e false p (w * (2*unit e) + b) := by
  have u := unit_pos e
  have bound : 2^(p+1) ≤ m.natAbs ∧ m.natAbs%2 = 1 := by
    have := Nat.two_pow_pos (p+1); split at eq <;> omega
  have low := (Nat.pow_le_pow_right (by decide : 0 < 2) (show p ≤ p+1 by omega)).trans bound.1
  let s : ℤ := if b < 0 then -1 else 1
  have er : m = 2*w+s := eq
  have err : |b/unit e - (s:ℝ)| < 1 := by
    rw [abs_lt] at small ⊢
    have bp := lt_or_gt_of_ne nz; unfold s; split <;> push_cast <;> constructor <;>
      first | rw [lt_sub_iff_add_lt,lt_div_iff₀ u]; rcases bp with bp|bp <;> linarith | rw [sub_lt_iff_lt_add,div_lt_iff₀ u]; rcases bp with bp|bp <;> linarith
  have exact' : w * (2*unit e) + b = ((m:ℝ) + (b/unit e - s)) * unit e := by
    rw [er]; push_cast; field_simp; ring
  rw [abs_lt] at err
  by_cases h : m < 0
  · refine ⟨⟨-(b/unit e - s),?_,.inr ⟨low,.inr ⟨rfl,by linarith,by linarith,bound.2,bound.1⟩⟩⟩⟩
    rw [exact']; simp [orient,h,abs_of_neg (by exact_mod_cast h : (m:ℝ)<0)]; ring_nf; simp
  · refine ⟨⟨b/unit e - s,?_,.inr ⟨low,.inr ⟨rfl,err.1,err.2,bound.2,bound.1⟩⟩⟩⟩
    rw [exact']; simp [orient,h,abs_of_nonneg (by exact_mod_cast (show 0 ≤ m by omega) : (0:ℝ)≤m)]

structure Top (a : D) (t : ℤ) : Prop where
  len : ∃ k : Nat, t = a.exponent.val+k ∧ Span (value a.mantissa).natAbs k

theorem top (a : D) (ha : Bounded a) : dyadic.Dyadic.top a ⦃ t => Top a t.val ⦄ := by
  unfold dyadic.Dyadic.top
  apply spec_bind (IScalar.cast_inBounds_spec .I128 _ (by scalar_tac)); intro e he
  apply spec_bind (length _ ha.mant ha.cap); intro k hk
  apply spec_bind (UScalar.hcast_inBounds_spec .I128 _ (by scalar_tac)); intro i hi
  step as ⟨t,ht⟩; exact ⟨k.val,by omega,hk⟩

theorem Top.range {a t} (h : Top a t) (ha : Bounded a) :
    a.exponent.val ≤ t ∧ t ≤ a.exponent.val+limit := by
  obtain ⟨k,rfl,hk⟩ := h.len; have := hk.le ha.fit; omega

theorem Top.upper {a t} (h : Top a t) : |real a| < unit t := by
  obtain ⟨k,rfl,hk⟩ := h.len; exact real_upper hk.1

theorem Top.lower {a t} (h : Top a t) (nz : value a.mantissa ≠ 0) : unit t ≤ 2*|real a| := by
  obtain ⟨k,rfl,hk⟩ := h.len
  rw [unit_add,unit_nat,real_abs,← mul_assoc,mul_comm (unit _)]
  apply mul_le_mul_of_nonneg_right _ (unit_pos _).le
  exact_mod_cast hk.lower (by omega)

def proxy (b : D) (f : I128) : Scaled :=
  ⟨if value b.mantissa < 0 then ⟨.Small (-1)#i64⟩ else ⟨.Small 1#i64⟩,f⟩

theorem proxy_val (b : D) (f : I128) :
    value (proxy b f).mantissa = if real b < 0 then -1 else 1 := by
  simp only [real_lt]; unfold proxy; split <;> rfl

theorem far_input (a b : D) (na : value a.mantissa ≠ 0) (nb : value b.mantissa ≠ 0)
    {t : ℤ} (ta : Top a t) (p : Nat) (f : I128) (fe : f.val+1 ≤ a.exponent.val)
    (fg : f.val+1 ≤ t-p-2) (sb : |real b| < unit (f.val+1))
    (z : Scaled) (hz : Sum (widen a) (proxy b f) z) :
    Input (value z.mantissa) z.exponent.val false p (real a+real b) := by
  have ep := proxy_val b f
  have ze := hz.align na (by rw [ep]; split <;> decide)
  rw [widen_exp,show (proxy b f).exponent = f by rfl,min_eq_right (by omega)] at ze
  let k := (a.exponent.val-(f.val+1)).toNat
  have ek : a.exponent.val = f.val+1+k := by unfold k; omega
  let w := value a.mantissa * (2:ℤ)^k
  have u := unit_pos f.val
  have u1 : unit (f.val+1) = 2*unit f.val := by rw [unit_add,show unit 1 = 2 by simp [unit],mul_comm]
  have ea : real a = w * (2*unit f.val) := by
    rw [real,ek,unit_add,u1,unit_nat]; unfold w; push_cast; ring
  have large : 2^(p+1) ≤ w.natAbs := by
    have ge' := (unit_mono.mpr (show f.val+1+↑(p+1)+1 ≤ t by omega)).trans (ta.lower na)
    rw [unit_add _ 1,show unit 1 = 2 by simp [unit],unit_add,unit_nat,u1,ea,abs_mul,abs_of_pos (by linarith : 0 < 2*unit f.val)] at ge'
    have g : (2:ℝ)^(p+1) ≤ |(w:ℝ)| := by
      apply (mul_le_mul_iff_left₀ (show 0 < 2*unit f.val by linarith)).mp; linarith
    exact_mod_cast (show (2:ℝ)^(p+1) ≤ w.natAbs by simpa)
  have sm := hz.eq
  rw [widen_real,ea,scaledValue,scaledValue,ze,ep] at sm
  change _ = _ + _ * unit f.val at sm
  have em : value z.mantissa = 2*w + if real b < 0 then -1 else 1 := by
    apply Int.cast_injective (α := ℝ)
    apply mul_right_cancel₀ u.ne'
    rw [sm]; push_cast; ring
  rw [ze,ea]
  exact surrogate _ w _ _ _ large (mt (real_zero b).mp nb) (by rwa [← u1]) em

end Cedar.Verified.Enclosure
