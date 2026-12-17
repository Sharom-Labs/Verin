module
public import Cedar.Verified.Trig.Quadrant
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Trig
open Enclosure Exp Real


theorem fine {m x f l r} {k : ℤ} {d : Nat} (hx : ScaledInt m f x) (hf : 0 < f)
    (hl : PiApprox (f-1) 3 l) (er : value r = value x - value l*(k:ℤ)) (hd : d = 1+3*k.natAbs) :
    |(value r:ℝ)-2^f*(m-k*(π/2))| ≤ (d:Nat) := by
  have piErr := hl.close
  rw [show (2:ℝ)^(f-1)*π = 2^f*(π/2) by
    conv => rhs; rw [← Nat.sub_add_cancel hf,pow_succ]
    ring] at piErr
  rw [er,Int.cast_sub,Int.cast_mul,show (value x:ℝ)-value l*k-2^f*(m-k*(π/2)) =
    (value x-m*2^f)-(value l-2^f*(π/2))*k by ring,hd]
  apply (abs_sub _ _).trans; rw [abs_mul]; push_cast
  rw [Nat.cast_natAbs,Int.cast_abs]; linarith [hx.close,mul_le_mul_of_nonneg_right piErr (abs_nonneg (k:ℝ))]

theorem coarse {m : ℝ} {r z : Integer} {w s d : Nat} {k : ℤ}
    (h : |(value r:ℝ)-2^(w+s)*(m-k*(π/2))| ≤ d)
    (e : value z = signed (decide (value r < 0)) ((value r).natAbs / 2^s)) :
    |reduced z w+k*(π/2)-m| * 2^w ≤ ((d/2^s+2:Nat):ℝ) := by
  have t := floor_error d (2^s) (by positivity); push_cast at t
  rw [add_sub_assoc,← sub_neg_eq_add,neg_sub,reduced,Log.rescale,e]
  apply (abs_sub_le _ _ _).trans; apply (add_le_add (signed_floor _ _) le_rfl).trans
  rw [show (value r:ℝ)/2^s-2^w*(m-k*(π/2)) = (value r-2^(w+s)*(m-k*(π/2)))/2^s by
    rw [pow_add]; field_simp,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^s)]
  push_cast; linarith [(abs_le.mp t).1,div_le_div_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2^s)]

theorem transport {w e r : U64} {a x y} {d : Nat} (hw : w.val ≤ 1048576)
    (h : Log.Estimate w.val x a e) (close : |x-y| * 2^w.val ≤ d) (er : r.val = e.val+d) :
    Log.Output y a r w := by
  refine ⟨hw,h.good,h.fit.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  rw [er,Nat.cast_add]; apply (abs_sub_le _ _ _).trans; apply add_le_add h.error
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^w.val),mul_comm]; exact close

def Both (x : ℝ) (z : Integer × Integer × U64 × U64) :=
  Log.Output (sin x) z.1 z.2.2.1 z.2.2.2 ∧ Log.Output (cos x) z.2.1 z.2.2.1 z.2.2.2

theorem restore {w e r : U64} {a b x y} {d : Nat} (hw : w.val ≤ 1048576)
    (h : Pair x w.val a b e) (close : |x-y| * 2^w.val ≤ d) (er : r.val = e.val+d) :
    Both y (a,b,r,w) := by
  have p : (0:ℝ) ≤ 2^w.val := by positivity
  exact ⟨transport hw h.1 ((mul_le_mul_of_nonneg_right (abs_sin_sub_sin_le x y) p).trans close) er,
         transport hw h.2 ((mul_le_mul_of_nonneg_right (abs_cos_sub_cos_le x y) p).trans close) er⟩
end Cedar.Verified.Trig
