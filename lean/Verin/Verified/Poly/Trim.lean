module
import all Aeneas.Data.List.List
public import Verin.Verified.Poly.Dense
@[expose] public section
open Aeneas Std Result WP Polynomial verin_polynomials.univariate
namespace Verin.Verified.Poly

abbrev Z := verin_arithmetic.integer.Integer
abbrev Q := verin_arithmetic.rational.Rational
abbrev ZP := integer.IntegerPolynomial
abbrev QP := rational.RationalPolynomial
abbrev Vec := alloc.vec.Vec
abbrev Buf := Aeneas.Std.Slice
abbrev Exec := verin_arithmetic.verin_execution.run.Run
abbrev Stop := verin_arithmetic.verin_execution.interrupt.Interrupt
abbrev ErrorP := verin_polynomials.error.PolynomialError

def zValid (p : ZP) := Fits valid p.coefficients.val ∧ trimmed value p.coefficients.val
def qValid (p : QP) := Fits Normal p.coefficients.val ∧ trimmed ratValue p.coefficients.val
noncomputable def zVal (p : ZP) : ℤ[X] := dense value p.coefficients.val
noncomputable def qVal (p : QP) : ℚ[X] := dense ratValue p.coefficients.val

def zRep (p : ℤ[X]) (x : ZP) := zValid x ∧ zVal x = p
def qRep (p : ℚ[X]) (x : QP) := qValid x ∧ qVal x = p

def success {α E : Type} (P : α → Prop) (r : core.result.Result α E) := ∃ x, r = .Ok x ∧ P x

abbrev z0 : Z := ⟨.Small 0#i64⟩
abbrev z1 : Z := ⟨.Small 1#i64⟩
abbrev q0 : Q := ⟨z0,z1⟩
abbrev q1 : Q := ⟨z1,z1⟩

theorem qclone (x : Q) : verin_arithmetic.rational.Rational.Insts.CoreCloneClone.clone x = ok x := by
  simp [verin_arithmetic.rational.Rational.Insts.CoreCloneClone.clone,integer_clone]

theorem qzero (x : Q) (h : Normal x) : verin_arithmetic.rational.Rational.is_zero x =
    ok (decide (ratValue x = 0)) := by
  simp [verin_arithmetic.rational.Rational.is_zero,zero_eq _ h.num,h.zero_iff]

variable {α R : Type} [CommRing R]

def Cut (f : α → R) (xs : List α) (n : Usize) := n.val ≤ xs.length ∧
  trimmed f (xs.take n.val) ∧ dense f (xs.take n.val) = dense f xs

theorem Cut.full {f : α → R} {xs : List α} {n : Usize} (h : Cut f xs n) (t : trimmed f xs) :
    n.val = xs.length := by
  have := h.1
  by_contra! ne
  have e := congrArg (fun p : R[X] => p.coeff (xs.length-1)) h.2.2
  rw [outside _ _ _ (by simp; omega),inside _ _ _ (by omega)] at e
  exact t (by omega) e.symm

-- Both extracted loops are definitionally this loop, specialized to their
-- coefficient zero test. In particular this also checks termination.
theorem scan (f : α → R) [DecidableEq R] (test : α → Result Bool) (xs : Buf α)
    (check : ∀ i, ∀ h : i < xs.val.length, test xs.val[i] = ok (decide (f xs.val[i] = 0))) :
    loop (fun n : Usize => do
      if n > 0#usize then
        let j ← n - 1#usize
        let x ← Slice.index_usize xs j
        let b ← test x
        if b then ok (.cont j) else ok (.done n)
      else ok (.done n)) xs.len ⦃ Cut f xs.val ⦄ := by
  apply loop.spec_decr_nat (fun n => n.val) (fun n => n.val ≤ xs.val.length ∧
    part f xs.val n.val = dense f xs.val)
  · rintro n ⟨le,e⟩
    split
    · step as ⟨j,hj⟩
      step as ⟨x,hx⟩
      have eq : n.val = j.val+1 := by omega
      rw [hx,check _ _]
      simp
      split
      · rename_i hz
        rw [eq,part,show atD f xs.val j.val = 0 by simp [atD,show j.val < xs.val.length by omega,hz]] at e
        simp at e
        simp only [spec_ok]; exact ⟨by omega,e,by omega⟩
      · rename_i nz
        simp only [spec_ok]; refine ⟨le,?_,by rw [part_take,e]⟩
        simp [trimmed,Nat.min_eq_left (show j.val+1 ≤ xs.val.length by omega),eq,nz]
    · have zero : n.val = 0 := by scalar_tac
      simp only [spec_ok]; exact ⟨le,by simp [zero,trimmed],by rw [part_take,e]⟩
  · simp [dense]

theorem zscan (xs : Buf Z) (h : Fits valid xs.val) : integer.normalized_length xs ⦃ Cut value xs.val ⦄ :=
  scan value verin_arithmetic.integer.Integer.is_zero xs (fun i hi => zero_eq _ (h i hi))

theorem qscan (xs : Buf Q) (h : Fits Normal xs.val) : rational.normalized_length xs ⦃ Cut ratValue xs.val ⦄ :=
  scan ratValue verin_arithmetic.rational.Rational.is_zero xs (fun i hi => qzero _ (h i hi))

theorem zscan_vec (v : Vec Z) (h : Fits valid v.val) : integer.normalized_length v.deref ⦃ Cut value v.val ⦄ := by
  simpa [alloc.vec.Vec.deref] using zscan v.deref (by simpa [alloc.vec.Vec.deref] using h)

theorem qscan_vec (v : Vec Q) (h : Fits Normal v.val) : rational.normalized_length v.deref ⦃ Cut ratValue v.val ⦄ := by
  simpa [alloc.vec.Vec.deref] using qscan v.deref (by simpa [alloc.vec.Vec.deref] using h)

theorem shrink (f : α → R) (P : α → Prop) (c : core.clone.Clone α) (a : α) (hc : c.clone a = ok a)
    (v : Vec α) (h : Fits P v.val) (n : Usize) (cut : Cut f v.val n) :
    alloc.vec.Vec.resize c v n a ⦃ w => Fits P w.val ∧ trimmed f w.val ∧ dense f w.val = dense f v.val ⦄ := by
  apply spec_mono (alloc.vec.Vec.resize_spec c v n a hc)
  intro w hw
  rw [show w.val = v.val.take n.val by simp [hw,List.resize,Nat.sub_eq_zero_of_le cut.1]]
  exact ⟨h.take _,cut.2⟩

end Verin.Verified.Poly
