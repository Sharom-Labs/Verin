module
public import Verin.Verified.Interval.TanhBox
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Interval
open Enclosure Exp Real

open Complex (I)

theorem turn {z a} (h : box z a) : intervals.times_i a ⦃ box (I*z) ⦄ := by
  unfold intervals.times_i; apply spec_bind (negative_ball h.2); intro b hb; simp [cloneBall,box,hb,h.1]

theorem back {z a} (h : box z a) : intervals.times_minus_i a ⦃ box (-I*z) ⦄ := by
  rw [intervals.times_minus_i,cloneBall,bind_ok]; apply spec_bind (negative_ball h.1); intro b hb; simp [box,hb,h.2]

theorem rotateAsin (z : ℂ) : -I*Rules.arcsin (I*z) = Rules.arsinh z := by
  rw [Rules.arcsin,← mul_assoc,neg_mul_neg,← sq,Complex.I_sq,neg_one_mul,mul_pow,Complex.I_sq,← mul_assoc,
    ← sq,Complex.I_sq,neg_one_mul,neg_one_mul,sub_neg_eq_add]
  rw [show -z + (1+z^2)^(1/2:ℂ) = -z + (1+(-z)^2)^(1/2:ℂ) by rw [neg_sq],← Rules.arsinh,Rules.arsinhNegate,neg_neg]

theorem rotateAtanh {z v} (h : Rules.artanhValue (I*z) = some v) : Rules.arctanValue z = some (-I*v) := by
  have nz := (Rules.artanhDomain (I*z)).mp (by simp [h])
  rw [Rules.artanhAt _ nz] at h
  rw [mul_pow,Complex.I_sq,neg_one_mul,sub_neg_eq_add] at nz
  rw [Rules.arctanAt z nz,← Option.some.inj h]; congr 1
  field_simp; rw [Complex.I_sq]; ring

theorem arsinhBox {k e s c t run} (env : Atan.Environment k e s run) (lg : Log.Environment c t run)
    (hr : ready (some run)) {z a} (h : box z a) (p : U64) (hp : p.val+48 ≤ 1048576) :
    (do let b ← intervals.times_i a
        let r ← inverse_trigonometric.complex_arcsin c t k e s b p run
        match r with
        | .Ok v => do let d ← intervals.times_minus_i v; ok (core.result.Result.Ok d)
        | .Err e => ok (.Err e)) ⦃ success (box (Rules.arsinh z)) ⦄ := by
  apply spec_bind (turn h); intro b hb
  apply spec_bind (asinBox env lg hr hb p hp); intro r t; cases r with
  | Err _ => simp
  | Ok v => apply spec_bind (back (success_ok.mp t)); intro d hd; rw [rotateAsin] at hd; simp [hd]

theorem atanBox {k e s c t run} (env : Atan.Environment k e s run) (lg : Log.Environment c t run)
    (hr : ready (some run)) {z a} (h : box z a) (p : U64) (hp : p.val+48 ≤ 1048576) :
    (do let b ← intervals.times_i a
        let r ← inverse_hyperbolic_tangent.complex_artanh c t k e s b p run
        match r with
        | .Ok v => do let d ← intervals.times_minus_i v; ok (core.result.Result.Ok d)
        | .Err e => ok (.Err e)) ⦃ success (Encloses (Rules.arctanValue z)) ⦄ := by
  apply spec_bind (turn h); intro b hb
  apply spec_bind (artanhBox env lg hr hb p hp); intro r t; cases r with
  | Err _ => simp
  | Ok v =>
    obtain ⟨q,eq,hq⟩ := success_ok.mp t
    apply spec_bind (back hq); intro d hd; rw [spec_ok,success_ok]; exact ⟨_,rotateAtanh eq,hd⟩

/-- A quarter turn can land on the real fast path, even on the lower
arctan cut. In these lemmas `b` is the rotated input and `eq` follows
from the exact-axis test. The None case for asin uses arsinhBox instead. -/
theorem atanImaginary {c t k u v run} (lg : Log.Environment c t run) (tr : Trig.Environment k u v run)
    (hr : ready (some run)) {z : ℂ} {x : ℝ} {b} (eq : I*z = x) (hb : FitsB x b)
    (p : U64) (hp : p.val+48 ≤ 1048576) :
    inverse_hyperbolic_tangent.real_artanh c t k b p run ⦃ success (fun r =>
      intervals.times_minus_i r ⦃ Encloses (Rules.arctanValue z) ⦄) ⦄ := by
  apply spec_mono (artanhReal lg tr hr hb p hp); intro r h d e
  obtain ⟨q,et,hq⟩ := h d e
  rw [← eq] at et
  apply spec_mono (back hq); intro a ha; exact ⟨_,rotateAtanh et,ha⟩

theorem arsinhImaginary {k e s c t run} (env : Atan.Environment k e s run) (lg : Log.Environment c t run)
    (hr : ready (some run)) {z : ℂ} {x : ℝ} {b} (eq : I*z = x) (hb : FitsB x b)
    (p : U64) (hp : 3*p.val+112 ≤ 1048576) :
    inverse_trigonometric.real_argument c t k e s b true p run ⦃ success (fun r => ∀ d, r = some d →
      intervals.times_minus_i d ⦃ box (Rules.arsinh z) ⦄) ⦄ := by
  apply spec_mono (arcAll env lg hr hb true p hp); intro r h a ea d ed
  have hd : box (Rules.arcsin (I*z)) d := by simpa [eq] using h a ea d ed
  rw [← rotateAsin]; exact back hd

theorem arctanXY {k e s run} (env : Atan.Environment k e s run) (hr : ready (some run))
    {x y : ℝ} {a b} (ha : Holds x a) (hb : Holds y b) (p : U64) (hp : p.val+24 ≤ 1048576) :
    point_angle.point_angle k e s b a p run ⦃ success (fun d => ∃ t : ℝ, Rules.arctanXYValue x y = some t ∧ Holds t d) ⦄ := by
  apply spec_mono (angleNz env hr (z := ⟨x,y⟩) ha hb p hp); intro r h d e
  obtain ⟨nz,hd⟩ := h d e
  have defd : Rules.ArctanXYDefined x y := by
    simp [Rules.ArctanXYDefined]; by_contra! k; exact nz (Complex.ext k.1 k.2)
  refine ⟨_,?_,hd⟩; simp [Rules.arctanXYValue,defd,show (x:ℂ)+y*I = ⟨x,y⟩ by apply Complex.ext <;> simp]
end Verin.Verified.Interval
