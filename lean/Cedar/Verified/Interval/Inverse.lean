module
public import Cedar.Verified.Interval.Root
public import Cedar.Verified.Interval.Formulas
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Interval
open Enclosure Exp Real

open inverse_trigonometric

theorem rootsSpec {z a run} (h : box z a) (p : U64) (hp : p.val ≤ limit) (hr : ready (some run)) :
    roots a p run ⦃ success (fun v => box (principal (1-z)) v.1 ∧ box (principal (1+z)) v.2) ⦄ := by
  unfold roots; apply spec_bind oneBall; intro o ho
  take_ok (sub_ball ho h.1 p hp) with b hb
  apply spec_bind (negative_ball h.2); intro i hi
  take_ok (add_ball ho h.1 p hp) with c hc
  rw [cloneBall,bind_ok]
  have l : box (1-z) ⟨b,i⟩ := by simp [box,hb,hi]
  have r : box (1+z) ⟨c,a.imaginary⟩ := by simp [box,hc,h.2]
  take_ok (principalRoot l p hp hr) with s hs
  take_ok (principalRoot r p hp hr) with t ht
  rw [spec_ok,success_ok]; exact ⟨hs,ht⟩

theorem crossSpec {x y z w a b c d run} (ha : Holds x a) (hb : Holds y b) (hc : Holds z c) (hd : Holds w d)
    (p : U64) (hp : p.val ≤ limit) (hr : ready (some run)) :
    cross a b c d p run ⦃ success (Holds (x*y-z*w)) ⦄ := by
  unfold cross; take_ok (mul_ball ha hb p hp run hr) with l hl
  take_ok (mul_ball hc hd p hp run hr) with r hr; exact sub_ball hl hr p hp

theorem asinBox {k e s c t run} (env : Atan.Environment k e s run) (lg : Log.Environment c t run)
    (hr : ready (some run)) {z a} (h : box z a) (p : U64) (hp : p.val+48 ≤ 1048576) :
    complex_arcsin c t k e s a p run ⦃ success (box (Rules.arcsin z)) ⦄ := by
  have := limit_eq; have g := guard; unfold complex_arcsin; step as ⟨w,ew⟩; have sw : w.val ≤ limit := by omega
  take_ok (rootsSpec h w sw hr) with v hv; obtain ⟨l,r⟩ := v; obtain ⟨hl,hr'⟩ := hv; simp only at hl hr' ⊢
  take_ok (crossSpec hl.1 hr'.1 hl.2 hr'.2 w sw hr) with q hq
  have pos := (branch (1-z^2)).1; rw [← complementProduct,Complex.mul_re] at pos
  take_ok (clamp hq pos) with d hd
  take_ok (angle env hr (z := ⟨_,z.re⟩) hd h.1 w (by omega)) with y hy
  take_ok (crossSpec hl.1 hr'.2 hl.2 hr'.1 w sw hr) with b hb
  take_ok (arsinhReal lg hr hb w (by omega)) with i hi
  obtain ⟨eq,ei⟩ := asinFormula z rfl rfl; simp [box,eq,ei,hy,hi]

theorem acosBox {k e s c t run} (env : Atan.Environment k e s run) (lg : Log.Environment c t run)
    (hr : ready (some run)) {z a} (h : box z a) (p : U64) (hp : p.val+48 ≤ 1048576) :
    complex_arccos c t k e s a p run ⦃ success (box (Rules.arccos z)) ⦄ := by
  have := limit_eq; have g := guard; unfold complex_arccos; step as ⟨w,ew⟩; have sw : w.val ≤ limit := by omega
  take_ok (rootsSpec h w sw hr) with v hv; obtain ⟨l,r⟩ := v; obtain ⟨hl,hr'⟩ := hv; simp only [cloneBall,bind_ok] at hl hr' ⊢
  take_ok (clamp hl.1 (branch _).1) with u hu
  take_ok (clamp hr'.1 (branch _).1) with d hd
  take_ok (angle env hr (z := ⟨(principal (1+z)).re,(principal (1-z)).re⟩) hd hu w (by omega)) with q hq
  take_ok (twiceBall hq) with y hy
  take_ok (crossSpec hr'.1 hl.2 hr'.2 hl.1 w sw hr) with b hb
  take_ok (arsinhReal lg hr hb w (by omega)) with i hi
  obtain ⟨eq,ei⟩ := acosFormula z rfl rfl; simp [box,eq,ei,hy,hi]

theorem dotNonneg (z : ℂ) : 0 ≤ (principal (z-1)).re*(principal (z+1)).re +
    (principal (z-1)).im*(principal (z+1)).im := by
  apply add_nonneg (mul_nonneg (branch _).1 (branch _).1)
  rcases lt_or_ge z.im 0 with h|h
  · change 0 ≤ (rootC _).im*(rootC _).im
    rw [rootNeg (z := z-1) (by simpa),rootNeg (z := z+1) (by simpa),neg_mul_neg]; positivity
  · change 0 ≤ (rootC _).im*(rootC _).im
    rw [rootIm (z := z-1) (by simpa),rootIm (z := z+1) (by simpa)]; positivity

theorem acoshBox {k e s c t run} (env : Atan.Environment k e s run) (lg : Log.Environment c t run)
    (hr : ready (some run)) {z a} (h : box z a) (p : U64) (hp : p.val+48 ≤ 1048576) :
    inverse_hyperbolic.complex_arcosh c t k e s a p run ⦃ success (box (Rules.arcosh z)) ⦄ := by
  have := limit_eq; have g := guard; unfold inverse_hyperbolic.complex_arcosh
  step as ⟨w,ew⟩; have sw : w.val ≤ limit := by omega
  apply spec_bind oneBall; intro o ho
  take_ok (sub_ball h.1 ho w sw) with b hb
  rw [cloneBall,bind_ok]
  take_ok (add_ball h.1 ho w sw) with d hd
  have l : box (z-1) ⟨b,a.imaginary⟩ := by simp [box,hb,h.2]
  have r : box (z+1) ⟨d,a.imaginary⟩ := by simp [box,hd,h.2]
  take_ok (principalRoot l w sw hr) with u hu
  take_ok (principalRoot r w sw hr) with v hv
  take_ok (mul_ball hu.1 hv.1 w sw run hr) with m hm
  take_ok (mul_ball hu.2 hv.2 w sw run hr) with n hn
  take_ok (add_ball hm hn w sw) with q hq
  take_ok (clamp hq (dotNonneg z)) with y hy
  take_ok (arsinhReal lg hr hy w (by omega)) with x hx
  take_ok (clamp hv.1 (branch _).1) with t ht
  take_ok (angle env hr (z := ⟨(principal (z+1)).re,(principal (z-1)).im⟩) ht hu.2 w (by omega)) with i hi
  take_ok (twiceBall hi) with j hj
  obtain ⟨eq,ei⟩ := acoshFormula z rfl rfl; rw [spec_ok,success_ok]; unfold box; rw [eq,ei]; exact ⟨hx,hj⟩
end Cedar.Verified.Interval
