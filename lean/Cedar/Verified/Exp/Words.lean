module
import all Aeneas.Data.List.List
public import Cedar.Verified.Ball.Elementary
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Exp
open Enclosure

abbrev M := limbs.Magnitude
abbrev digits (m : M) := m.limbs.val
abbrev count (m : M) := (digits m).length
abbrev number (m : M) := mag (digits m)

theorem padded (xs : List U64) (n : Nat) : mag (xs ++ List.replicate n 0#u64) = mag xs := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ',← List.append_assoc,mag_push,ih]; simp

theorem from_int (x : Integer) (hx : valid x) (rx : room x) (n : Usize) : limbs.Magnitude.of x n
    ⦃ success (fun a => count a = n.val ∧ number a = (value x).natAbs) ⦄ := by
  unfold limbs.Magnitude.of; apply spec_bind (unpack x hx rx); rintro w ⟨_,_,e⟩
  dsimp only; split
  · simp [limbs.overflow]
  have le : w.val.length ≤ n.val := by scalar_tac
  apply spec_bind (alloc.vec.Vec.resize_spec _ _ _ _ rfl); intro z hz
  simp [count,number,digits,hz,List.resize,List.take_of_length_le le,padded,e]; omega

theorem to_int (a : M) : limbs.Magnitude.to_integer a false
    ⦃ z => valid z ∧ value z = number a ⦄ := by
  simp only [limbs.Magnitude.to_integer,Integer.from_sign_and_limbs]
  apply spec_bind (clone_spec _); rintro v rfl
  simpa [number,digits] using pack_all false a.limbs

theorem empty (n : Usize) : limbs.Magnitude.zero n ⦃ m => count m = n.val ∧ number m = 0 ⦄ := by
  unfold limbs.Magnitude.zero
  apply spec_bind (zeroed n); rintro v ⟨l,e⟩; exact (spec_ok _).mpr ⟨l,e⟩

theorem width (w : U64) (hw : w.val ≤ 2*limit) : limbs.length_for w
    ⦃ n => n.val = (w.val+4)/64+1 ⦄ := by
  have := space; unfold limbs.length_for
  apply spec_bind (UScalar.cast_inBounds_spec .Usize w (by scalar_tac)); intro i hi
  step as ⟨a,ha⟩; step as ⟨b,hb⟩; step as ⟨c,hc⟩; scalar_tac

theorem assign (a b : M) (h : count a = count b) : limbs.Magnitude.assign a b ⦃ z => z = b ⦄ := by
  unfold limbs.Magnitude.assign
  suffices limbs.Magnitude.assign_loop a b 0#usize ⦃ w => w.val = digits b ⦄ by
    apply spec_bind this; intro w hw
    have : w = b.limbs := by cases w; cases b with | mk v => cases v; congr 1; apply Slice.ext; exact hw
    simp [this]
  have := b.limbs.property
  unfold limbs.Magnitude.assign_loop
  apply loop.spec_decr_nat (fun (_,i) => count b-i.val)
    (fun (m,i) => i.val ≤ count b ∧ count m = count b ∧ (digits m).take i.val = (digits b).take i.val)
  · rintro ⟨m,i⟩ ⟨le,l,e⟩; simp only [limbs.Magnitude.assign_loop.body]
    unfold count digits at *
    split
    · step as ⟨d,hd⟩; step as ⟨_,back,_,hb⟩; step as ⟨j,hj⟩
      simp [hb,hj]; rw [List.take_succ_eq_append_getElem (by simp; scalar_tac),
        List.take_succ_eq_append_getElem (by scalar_tac : i.val < b.limbs.val.length)]
      simp [List.take_set_of_le,e,hd]; scalar_tac
    · have eq : i.val = b.limbs.val.length := by scalar_tac
      rw [eq,List.take_of_length_le l.le,List.take_length] at e; exact (spec_ok _).mpr e
  · simp [h]
end Cedar.Verified.Exp
