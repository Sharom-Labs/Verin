module
public import Cedar.Verified.Exact
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer
namespace Cedar.Verified

theorem integer_clone (x : Integer) : Integer.Insts.CoreCloneClone.clone x = ok x := by
  rcases x with ⟨i | ⟨b,v⟩⟩
  · simp [Integer.Insts.CoreCloneClone.clone,Representation.Insts.CoreCloneClone.clone,core.clone.impls.CloneI64.clone,lift]
  · have h := clone_spec v
    cases he : alloc.vec.CloneVec.clone core.clone.CloneU64 v <;> simp [he] at h
    subst_vars
    simp [Integer.Insts.CoreCloneClone.clone,Representation.Insts.CoreCloneClone.clone,
      core.clone.impls.CloneBool.clone,he,lift]

theorem zero_eq (a : Integer) (ha : valid a) :
    Integer.is_zero a = ok (decide (value a = 0)) := by
  rcases a with ⟨i | ⟨b,v⟩⟩
  · exact is_zero_small i
  · cases b <;> simp [valid,value,Integer.is_zero] at ha ⊢ <;> omega

theorem negative_eq (a : Integer) (ha : valid a) :
    Integer.is_negative a = ok (decide (value a < 0)) := by
  rcases a with ⟨i | ⟨b,v⟩⟩
  · simp [Integer.is_negative,value]; rfl
  · cases b <;> simp [valid,value,Integer.is_negative] at ha ⊢; omega

theorem one_eq (a : Integer) (ha : valid a) :
    Integer.Insts.CoreCmpPartialEqInteger.eq a ⟨.Small 1#i64⟩ = ok (decide (value a = 1)) := by
  rcases a with ⟨i | ⟨b,v⟩⟩
  · have eq : (i = 1#i64) ↔ i.val = 1 := by constructor <;> scalar_tac
    simp only [Integer.Insts.CoreCmpPartialEqInteger.eq,Representation.Insts.CoreCmpPartialEqRepresentation.eq,
      core.cmp.impls.PartialEqI64.eq,value,lift]
    split
    · simp [eq]; rfl
    · exact False.elim (by contradiction)
  · simp only [Integer.Insts.CoreCmpPartialEqInteger.eq,Representation.Insts.CoreCmpPartialEqRepresentation.eq,value]
    split
    · rename_i bad; change (1#isize : Isize) = 0#isize at bad; scalar_tac
    cases b <;> simp [valid] at ha ⊢ <;> omega

theorem all_eq (xs ys : List U64) (len : xs.length = ys.length) :
    List.allM (fun (x,y) => core.cmp.PartialEqU64.eq x y) (xs.zip ys) = ok (decide (xs = ys)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all; rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp at len
      rw [List.zip_cons_cons,List.allM_cons,ih ys len]
      by_cases eq : x = y
      · subst y; simp [liftFun2,core.cmp.impls.PartialEqU64.eq]
      · simp [liftFun2,core.cmp.impls.PartialEqU64.eq,eq]; rfl

theorem integer_equal (a b : Integer) : Integer.Insts.CoreCmpPartialEqInteger.eq a b
    ⦃ t => t = true ↔ a = b ⦄ := by
  rcases a with ⟨x | ⟨s,v⟩⟩ <;> rcases b with ⟨y | ⟨t,w⟩⟩ <;>
    simp only [Integer.Insts.CoreCmpPartialEqInteger.eq,Representation.Insts.CoreCmpPartialEqRepresentation.eq] <;> split
  · simp [lift,core.cmp.impls.PartialEqI64.eq]
  · contradiction
  · rename_i bad; change (0#isize : Isize) = 1#isize at bad; scalar_tac
  · simp
  · rename_i bad; change (1#isize : Isize) = 0#isize at bad; scalar_tac
  · simp
  · simp [core.cmp.impls.PartialEqBool.eq]
    split
    · rename_i eq; subst t
      unfold alloc.vec.partial_eq.PartialEqVec.eq
      split
      · rename_i len; rw [all_eq _ _ len]; simp; exact ⟨alloc.vec.Vec.ext v w,fun e => by rw [e]⟩
      · rename_i ne; simp; intro h; subst w; exact ne rfl
    · simp_all
  · contradiction

end Cedar.Verified
