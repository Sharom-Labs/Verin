module
public import Cedar.Verified.Atan.Reduction
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Atan
open Enclosure Exp Real

theorem gt {a b : Integer} (ha : valid a) (hb : valid b) :
    core.cmp.PartialOrd.gt.trait_default Integer.Insts.CoreCmpPartialOrdInteger a b
    ⦃ r => r = decide (value b < value a) ⦄ := by
  simp only [core.cmp.PartialOrd.gt.trait_default,core.cmp.PartialOrd.gt.default,core.cmp.PartialOrd.gt_body,
    Integer.Insts.CoreCmpPartialOrdInteger.partial_cmp]
  have t := cmp_spec a b ha hb
  cases e : Integer.Insts.CoreCmpOrd.cmp a b <;> simp [e] at t
  simp [t,compare_gt_iff_gt]

theorem inverse {a u : Integer} {w : U64} (hw : w.val ≤ 1048576) (ha : valid a) (la : limbs a ≤ 3*limit)
    (hu : valid u) (eu : value u = 2^w.val) (lt : value u < value a) (run : Exec) (hr : ready (some run)) :
    fixed.quotient u a w run ⦃ success (fun q => UnitArg w.val q ∧
      |arctan (reduced q w.val) - arctan (reduced a w.val)⁻¹| * 2^w.val ≤ 1) ⦄ := by
  have := limit_eq; have lu := (show UnitArg w.val u from ⟨hu,by rw [eu]; positivity,eu.le⟩).fit
  have pu : 0 < value u := by rw [eu]; positivity
  have pa := pu.trans lt
  apply spec_mono (division hu ha pa (by omega) (by omega) w (by omega) run hr); intro r t q e
  obtain ⟨hq,hz,b,eb,(⟨pb,lb⟩|⟨_,_⟩)⟩ := t q e
  · refine ⟨⟨hq,?_,?_⟩,?_⟩
    · by_contra! neg
      have := mul_le_mul_of_nonneg_right (show value q ≤ -1 by omega) pa.le
      nlinarith [show 0 < value u * 2^w.val by positivity]
    · apply le_of_mul_le_mul_right _ pa; nlinarith [mul_le_mul_of_nonneg_right lt.le (show (0:ℤ) ≤ 2^w.val by positivity)]
    · apply (mul_le_mul_of_nonneg_right (lip _ _) (by positivity)).trans
      simpa [reduced,eu] using hz
  · omega

theorem direct {w : U64} {x : ℝ} {a v : Integer} {e d : U64}
    (ha : ScaledInt x w.val a) (hv : Approx w.val (arctan (reduced a w.val)) e.val v) (ed : d.val = e.val+1) :
    Approx w.val (arctan x) d.val v := by
  refine ⟨hv.good,?_⟩; rw [ed,Nat.cast_add,Nat.cast_one]
  apply (abs_sub_le _ _ _).trans; apply add_le_add hv.close
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^w.val),mul_comm]
  apply (mul_le_mul_of_nonneg_right (lip _ _) (by positivity)).trans
  rw [reduced,Log.rescale,mul_comm]; exact ha.close

theorem reciprocal {w : U64} {x : ℝ} {a q v u r : Integer} {e d : U64} (ha : ScaledInt x w.val a)
    (pa : 0 < value a) (pw : 8 ≤ w.val)
    (hq : |arctan (reduced q w.val) - arctan (reduced a w.val)⁻¹| * 2^w.val ≤ 1)
    (hv : Approx w.val (arctan (reduced q w.val)) e.val v) (hu : Trig.PiApprox (w.val-1) 3 u)
    (hr : valid r) (er : value r = value u - value v) (ed : d.val = e.val+2+3) :
    Approx w.val (arctan x) d.val r := by
  have t : |arctan (reduced a w.val)-arctan x| * 2^w.val ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right (lip _ _) (by positivity)).trans
    rw [reduced,Log.rescale,mul_comm]; exact ha.close
  have h := hu.close
  rw [show (2:ℝ)^(w.val-1)*π = 2^w.val*(π/2) by
    conv => rhs; rw [← Nat.sub_add_cancel (show 1 ≤ w.val by omega),pow_succ]
    ring] at h
  rw [arctan_inv_of_pos (by unfold reduced; positivity : 0 < reduced a w.val)] at hq
  rw [← abs_of_pos (by positivity : (0:ℝ)<2^w.val),← abs_mul] at hq t
  refine ⟨hr,?_⟩; rw [er,Int.cast_sub,ed,abs_le]; push_cast
  constructor <;> linarith [(abs_le.mp t).1,(abs_le.mp t).2,(abs_le.mp hq).1,(abs_le.mp hq).2,
    (abs_le.mp h).1,(abs_le.mp h).2,(abs_le.mp hv.close).1,(abs_le.mp hv.close).2]
end Cedar.Verified.Atan
