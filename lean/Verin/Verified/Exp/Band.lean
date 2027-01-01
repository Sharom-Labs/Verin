module
public import Verin.Verified.Exp.Point
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Exp
open Enclosure

/-- A binary window. The lower edge is a grid, not a lower bound on
    magnitude: zero belongs to every window. -/
structure Band (l h : ℤ) (a : D) : Prop where
  good : Canonical a
  grid : ∃ z : ℤ, real a = z * unit l
  high : |real a| < unit h

theorem translate {l e : ℤ} (le : l ≤ e) (z : ℤ) : ∃ m : ℤ, (z:ℝ) * unit e = m * unit l := by
  refine ⟨z*2^(e-l).toNat,?_⟩
  have eq : unit e = unit ↑(e-l).toNat * unit l := by rw [← unit_add,show ((e-l).toNat:ℤ)+l = e by omega]
  rw [eq,unit_nat]; push_cast; ring

theorem on_grid {a : D} {l : ℤ} (le : l ≤ a.exponent.val) : ∃ z : ℤ, real a = z * unit l :=
  translate le _

theorem Band.mono {l h l' h' a} (ha : Band l h a) (lo : l' ≤ l) (hi : h ≤ h') : Band l' h' a := by
  obtain ⟨z,hz⟩ := ha.grid
  exact ⟨ha.good,by rw [hz]; exact translate lo z,ha.high.trans_le (unit_mono.mpr hi)⟩

theorem Band.lower {l h a} (ha : Band l h a) (nz : real a ≠ 0) : l ≤ a.exponent.val := by
  obtain ⟨z,hz⟩ := ha.grid
  by_contra! lt
  have e : unit l = unit ↑(l-a.exponent.val).toNat * unit a.exponent.val := by
    rw [← unit_add,show ((l-a.exponent.val).toNat:ℤ)+a.exponent.val = l by omega]
  rw [real,e,← mul_assoc,mul_left_inj' (unit_pos _).ne',unit_nat] at hz
  have eq : value a.mantissa = z * 2^(l-a.exponent.val).toNat := by exact_mod_cast hz
  have dv : 2 ∣ (value a.mantissa).natAbs := by
    rw [eq,Int.natAbs_mul,Int.natAbs_pow]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have ne := mt (real_zero a).mpr nz
  rcases ha.good.reduced with h|h <;> omega

theorem Band.range {l h a} (ha : Band l h a) (nz : real a ≠ 0) : l ≤ a.exponent.val ∧ a.exponent.val ≤ h :=
  ⟨ha.lower nz,unit_mono.mp ((abs_fit_exp (mt (real_zero a).mpr nz)).trans ha.high.le)⟩

theorem Band.bd {l h a} (ha : Band l h a) (cap : h-l ≤ limit) : Bounded a := by
  refine ⟨ha.good,?_⟩
  by_cases z : real a = 0
  · rw [real_zero] at z; simp [precision,z]
  have := ha.lower z
  have le := ha.high.trans_le (unit_mono.mpr (show h ≤ a.exponent.val + limit by omega))
  rw [real_abs,unit_add,unit_nat,mul_comm (unit _)] at le
  have k := (mul_lt_mul_iff_left₀ (unit_pos _)).mp le
  unfold precision; exact_mod_cast k

theorem band_add {l h a b} (ha : Band l h a) (hb : Band l h b) (cap : h-l ≤ limit) :
    dyadic.Dyadic.add a b ⦃ success (fun c => Band l (h+1) c ∧ real c = real a+real b) ⦄ := by
  have safe : endpointBudget ⟨a,b⟩ := by
    by_cases za : real a = 0
    · exact .inr (.inr za)
    by_cases zb : real b = 0
    · exact .inr (.inl zb)
    have := ha.range za; have := hb.range zb
    left; simp only [close,widen_exp]; omega
  unfold dyadic.Dyadic.add
  apply spec_bind (far (ha.bd cap) (hb.bd cap)); rintro (_|_) -
  swap
  · simp
  simp only [Bool.false_eq_true,ite_false,of_eq,bind_ok,dyadic.scaled.Scaled.into_dyadic]
  apply spec_bind (add_or_zero _ _ (ha.bd cap).light (hb.bd cap).light (by simpa [endpointBudget] using safe))
  intro z hz
  apply spec_mono (normalize _ hz.good hz.cap _ (by have := hz.safe; omega))
  intro r hr c ec; have hc := hr c ec
  have e : real c = real a+real b := by rw [hc.eq]; exact hz.eq.trans (by simp)
  refine ⟨⟨hc.toCanonical,?_,?_⟩,e⟩
  · obtain ⟨u,eu⟩ := ha.grid; obtain ⟨v,ev⟩ := hb.grid
    exact ⟨u+v,by rw [e,eu,ev,Int.cast_add,add_mul]⟩
  · rw [e,unit_add,show unit 1 = 2 by simp [unit]]
    linarith [abs_add_le (real a) (real b),ha.high,hb.high]

theorem band_sub {l h a b} (ha : Band l h a) (hb : Band l h b) (cap : h-l ≤ limit) :
    dyadic.Dyadic.subtract a b ⦃ success (fun c => Band l (h+1) c ∧ real c = real a-real b) ⦄ := by
  unfold dyadic.Dyadic.subtract
  apply spec_bind (negate b (hb.bd cap)); rintro d ⟨hd,ed⟩
  obtain ⟨v,ev⟩ := hb.grid
  have h : Band l h d := ⟨hd.toCanonical,⟨-v,by simp [ed,ev]⟩,by rw [ed,abs_neg]; exact hb.high⟩
  simpa only [ed,sub_eq_add_neg] using band_add ha h cap
end Verin.Verified.Exp
