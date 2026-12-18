module

public import Cedar.Verified.Poly.Coefficients
public import Cedar.Verified.Poly.ProductFits

/-! The integer product is correct whenever it returns `Ok`, with no
    readiness or size assumption, so integer single-term and schoolbook
    multiplication meet their contracts unconditionally. -/
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer magnitude.multiplication
namespace Cedar.Verified

private theorem okOf {α : Type} {x : Result α} {p : α → Prop} (s : x ⦃ p ⦄) {y : α}
    (h : x = ok y) : p y := by
  rw [h] at s
  simpa [WP.spec_ok] using s

private theorem bindOk {α β : Type} {x : Result α} {k : α → Result β} {y : β}
    (h : Aeneas.Std.bind x k = ok y) : ∃ a, x = ok a ∧ k a = ok y := by
  cases x <;> simp_all

/-- A successful magnitude product of normalized inputs is right. -/
theorem magnitudeProductOk (a b : View) (run : Run) (na : normalized a.val) (nb : normalized b.val)
    {v : Words} (h : multiply a b run = ok (.Ok v)) :
    normalized v.val ∧ mag v.val = mag a.val * mag b.val := by
  have fits := multiplyFits a b run na nb h
  rcases multiplyReady a b run h with r | same
  · obtain ⟨w, e, nw, ew⟩ := okOf (multiplyWordsLe a b run r fits) h
    cases e
    exact ⟨nw, ew⟩
  · rw [same] at h
    obtain ⟨w, e, nw, ew⟩ := okOf (multiplyWordsLe a b none rfl fits) h
    cases e
    exact ⟨nw, ew⟩

/-- The integer product is correct whenever it returns `Ok`. -/
theorem zProductHolds (run : cedar_arithmetic.cedar_execution.run.Run) : Poly.Multivariate.zProductPartial run := by
  unfold Poly.Multivariate.zProductPartial
  intro x y z hx hy h
  unfold arithmetic.Integer.multiply at h
  have negx := negative x hx
  have negy := negative y hy
  rcases x with ⟨i | ⟨b, v⟩⟩ <;> rcases y with ⟨j | ⟨c, w⟩⟩
  · obtain ⟨z', e, r⟩ := okOf (multiply_small_spec i j (some run)) h
    cases e
    exact r
  all_goals
    simp only [arithmetic.Integer.multiply_checked] at h
    obtain ⟨⟨p, q⟩, hp, h⟩ := bindOk h
    simp only [uncurry] at h
    obtain ⟨⟨p', q'⟩, hp', h⟩ := bindOk h
    simp only [uncurry] at h
    obtain ⟨r, hm, h⟩ := bindOk h
    have wp := wordsOk _ hx hp
    have wq := wordsOk _ hy hp'
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok u =>
      obtain ⟨nu, eu⟩ := magnitudeProductOk p p' (some run) wp.1 wq.1 hm
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨s, hs, h⟩ := bindOk h
      obtain ⟨t, ht, h⟩ := bindOk h
      obtain ⟨k, hk, h⟩ := bindOk h
      simp only [ok.injEq, core.result.Result.Ok.injEq] at h
      subst h
      obtain ⟨vk, ek⟩ := okOf (pack (s != t) u nu) hk
      refine ⟨vk, ?_⟩
      have es := okOf negx hs
      have et := okOf negy ht
      change value k = signed (s != t) (mag u.val) at ek
      simp only at wp wq
      rw [ek, eu, wp.2, wq.2, signed_mul, es, et]

end Cedar.Verified

namespace Cedar.Verified.Poly.Multivariate

/-- Integer single-term multiplication meets its contract unconditionally. -/
theorem zScale (n : Nat) (o : Order) (a : ZS) (m : M) (c : Z) (run : Exec) :
    zScaleSpec n o a m c run :=
  zScaleOfProduct n o a m c run (zProductHolds run)

/-- Integer schoolbook multiplication meets its contract unconditionally. -/
theorem zMultiply (n : Nat) (o : Order) (a b : ZS) (run : Exec) : zMultiplySpec n o a b run :=
  zMultiplyOfProduct n o a b run (zProductHolds run)

end Cedar.Verified.Poly.Multivariate
