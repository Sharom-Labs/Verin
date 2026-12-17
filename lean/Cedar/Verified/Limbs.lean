module
import all Aeneas.Data.List.List
public import Cedar.Verified.Compare
public import Cedar.Verified.Wide
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer
namespace Cedar.Verified

abbrev Words := alloc.vec.Vec U64
abbrev View := Aeneas.Std.Slice U64

theorem low_prefix (xs : List U64) (n : Nat) : low (xs.take n) n = low xs n := by
  suffices ∀ m ≤ n, low (xs.take n) m = low xs m from this n le_rfl
  intro m
  induction m with
  | zero => simp [low]
  | succ m ih => intro h; simp [low,ih (by omega),show m < n by omega]

theorem mag_push (xs : List U64) (a : U64) :
    mag (xs ++ [a]) = mag xs + a.val * 2^(64*xs.length) := by
  have h := low_prefix (xs ++ [a]) xs.length
  simp at h
  simp [mag,low,h]

theorem low_extra (xs : List U64) (n : Nat) (h : xs.length ≤ n) : low xs n = mag xs := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih => simp [low, List.getElem?_eq_none h, ih]

theorem trim_all (v : Words) : magnitude.trim v
    ⦃ w => normalized w.val ∧ mag w.val = mag v.val ⦄ := by
  have loopOk : magnitude.trim_loop v v.len ⦃ i => i.val ≤ v.val.length ∧
      normalized (v.val.take i.val) ∧ low v.val i.val = mag v.val ⦄ := by
    unfold magnitude.trim_loop
    apply loop.spec_decr_nat (fun i => i.val) (fun i => i.val ≤ v.val.length ∧
      low v.val i.val = mag v.val)
    · rintro i ⟨hi,e⟩
      simp only [magnitude.trim_loop.body]
      split
      · step as ⟨j,hj⟩
        step as ⟨a,ha⟩
        split
        · rename_i hz
          rw [show i.val = j.val+1 by omega, low_succ _ _ (by omega), ← ha,hz] at e
          simp at e
          simp only [spec_ok]; exact ⟨by omega,e,by omega⟩
        · rename_i nz
          simp only [spec_ok]
          refine ⟨hi,?_,e⟩
          simp [normalized, Nat.min_eq_left hi]
          intro _
          simpa [ha,hj] using nz
      · have hz : i.val = 0 := by scalar_tac
        simp [normalized,hz] at e ⊢; exact e
    · simp [mag]
  unfold magnitude.trim
  dsimp only
  apply spec_bind loopOk
  rintro i ⟨hi,hn,e⟩
  split
  · apply spec_mono (alloc.vec.Vec.resize_spec _ _ _ _ rfl)
    intro w hw
    have eq : w.val = v.val.take i.val := by simp [hw, List.resize,Nat.sub_eq_zero_of_le hi]
    rw [eq]
    exact ⟨hn,by simp [mag, Nat.min_eq_left hi,low_prefix,e]⟩
  · have eq : i.val = v.val.length := by scalar_tac
    simp [eq] at hn; simp [hn]


theorem pack_all (b : Bool) (v : Words) : Integer.from_sign_magnitude b v
    ⦃ z => valid z ∧ value z = if b then -(mag v.val : Int) else mag v.val ⦄ := by
  have h := trim_all v
  unfold Integer.from_sign_magnitude
  apply spec_bind h
  rintro w ⟨hn,e⟩
  have p := pack b w hn
  unfold Integer.from_sign_magnitude at p
  have ht := trim_spec w hn
  cases he : magnitude.trim w <;> simp [he] at ht
  subst_vars
  simp [he,e] at p
  simpa using p

def signed (b : Bool) (n : Nat) : Int := if b then -(n : Int) else n

/-- Separate the resource precondition from normal form. Addition computes
    `long.len() + 1` before allocating. The model permits length `usize::MAX`,
    unlike a real Rust Vec of eight-byte elements. -/
def room (x : Integer) : Prop := match x.representation with
  | .Small _ => True
  | .Big _ v => v.val.length < Usize.max

theorem unpack (x : Integer) (hx : valid x) (hr : room x) :
    Integer.magnitude x ⦃ v => normalized v.val ∧ v.val.length < Usize.max ∧
      mag v.val = (value x).natAbs ⦄ := by
  rcases x with ⟨i | ⟨b,v⟩⟩
  · simp only [Integer.magnitude]
    split
    · have absOk : magnitude.magnitude_of_i64 i ⦃ a => a.val = i.val.natAbs ⦄ := by
        unfold magnitude.magnitude_of_i64
        split
        · simp only [spec_ok]; scalar_tac
        · step; step; scalar_tac
      apply spec_bind absOk
      intro a ha
      step as ⟨w,hw⟩
      · simp [alloc.vec.Vec.with_capacity]; scalar_tac
      simp [hw,alloc.vec.Vec.with_capacity,normalized,mag,low,value,ha]; scalar_tac
    · simp [alloc.vec.Vec.with_capacity,normalized,mag,low,value]; scalar_tac
  · simp only [Integer.magnitude]
    apply spec_mono (clone_spec v)
    intro w hw; subst w
    exact ⟨hx.1,hr,by cases b <;> simp [value]⟩

end Cedar.Verified
