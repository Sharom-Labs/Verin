module
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring

/-! A printed series `T + O(R)` stands for all functions that differ from `T`
    by at most a multiple of `R` along the approach `l`. Reading it back
    replaces `T` by the terms before the order and `R` by a power of the
    local variable times a power of its logarithm. -/
@[expose] public section
namespace Verin.Rules
open Filter Asymptotics

variable {ι : Type*} {l : Filter ι} {T J R E : ι → ℂ}

/-- The functions that `T + O(R)` stands for. -/
def SeriesClass (l : Filter ι) (T R : ι → ℂ) : Set (ι → ℂ) :=
  {f | (fun x => f x - T x) =O[l] R}

/-- Two printed series stand for the same functions exactly if their terms
    differ by no more than the remainder and the remainders have the same
    size. Nothing weaker will do. -/
theorem seriesClassEqual : SeriesClass l T R = SeriesClass l J E ↔
    (fun x => T x - J x) =O[l] E ∧ R =Θ[l] E := by
  constructor
  · intro h
    have member (f : ι → ℂ) : (fun x => f x - T x) =O[l] R ↔ (fun x => f x - J x) =O[l] E :=
      Set.ext_iff.mp h f
    have terms : (fun x => T x - J x) =O[l] E :=
      (member T).mp ((isBigO_zero R l).congr_left fun x => (sub_self (T x)).symm)
    have back : (fun x => J x - T x) =O[l] R :=
      (member J).mpr ((isBigO_zero E l).congr_left fun x => (sub_self (J x)).symm)
    have up : (fun x => T x + R x - J x) =O[l] E := (member fun x => T x + R x).mp
      ((isBigO_refl R l).congr_left fun x => (add_sub_cancel_left (T x) (R x)).symm)
    have down : (fun x => J x + E x - T x) =O[l] R := (member fun x => J x + E x).mpr
      ((isBigO_refl E l).congr_left fun x => (add_sub_cancel_left (J x) (E x)).symm)
    exact ⟨terms, (up.sub terms).congr_left fun x => by ring,
      (down.sub back).congr_left fun x => by ring⟩
  · rintro ⟨terms, size⟩
    ext f
    change (fun x => f x - T x) =O[l] R ↔ (fun x => f x - J x) =O[l] E
    rw [size.isBigO_congr_right]
    exact ⟨fun h => (h.add terms).congr_left fun x => sub_add_sub_cancel (f x) (T x) (J x),
      fun h => (h.sub terms).congr_left fun x => sub_sub_sub_cancel_right (f x) (T x) (J x)⟩

/-- The leading term of a remainder gives its size: this is what reading `R`
    by its expansion uses, with `c = 1` or `c = -1`. -/
theorem seriesRemainderSize {c : ℂ} (hc : c ≠ 0)
    (h : (fun x => R x - c * E x) =o[l] E) : R =Θ[l] E := by
  have scaled : (fun x => R x - c * E x) =o[l] fun x => c * E x :=
    h.trans_isBigO (isBigO_self_const_mul hc E l)
  constructor
  · exact (h.isBigO.add ((isBigO_refl E l).const_mul_left c)).congr_left
      fun x => sub_add_cancel (R x) (c * E x)
  · exact (isBigO_self_const_mul hc E l).trans
      (scaled.right_isBigO_add.congr_right fun x => sub_add_cancel (R x) (c * E x))

end Verin.Rules
