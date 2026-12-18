module
public import Verin.Verified.Poly.MonomialSuccess

/-! Progress invariant for both bounded merges: output length is at most
    the number of inputs consumed; no output coefficient grows beyond one
    addition, subtraction, or negation. -/
@[expose] public section
namespace Verin.Verified.Poly.Multivariate
open Aeneas Std Result WP ControlFlow verin_polynomials.multivariate
variable {C T : Type} {n : Nat}

def FitsTerms (B : C → Prop) (ts : List (M × C)) := ∀ t ∈ ts, B t.2

abbrev MergeState (C : Type) := Vec (M × C) × Usize × Usize

def Progress (left right : Nat) (B : C → Prop) (v : Vec (M × C)) (i j : Usize)
    (body : Result (ControlFlow (MergeState C) T)) :=
  ∃ (w : Vec (M × C)) (k l : Usize), body = ok (.cont (w,k,l)) ∧ k.val ≤ left ∧ l.val ≤ right ∧
    i.val+j.val < k.val+l.val ∧ w.val.length ≤ v.val.length+1 ∧ FitsTerms B w.val

theorem mergeWalk (left right : Nat) (B : C → Prop) (finish : Vec (M × C) → T)
    (body : MergeState C → Result (ControlFlow (MergeState C) T))
    (advance : ∀ (v : Vec (M × C)) (i j : Usize), i.val ≤ left → j.val ≤ right → v.val.length ≤ i.val+j.val →
      FitsTerms B v.val → i.val+j.val < left+right → Progress left right B v i j (body (v,i,j)))
    (stop : ∀ (v : Vec (M × C)) (i j : Usize), i.val = left → j.val = right → body (v,i,j) = ok (.done (finish v)))
    (v : Vec (M × C)) (i j : Usize) (hi : i.val ≤ left) (hj : j.val ≤ right)
    (len : v.val.length ≤ i.val+j.val) (fit : FitsTerms B v.val) :
    ∃ w, loop body (v,i,j) = ok (finish w) ∧ w.val.length ≤ left+right ∧ FitsTerms B w.val := by
  rw [loop]
  by_cases more : i.val+j.val < left+right
  · obtain ⟨w,k,l,e,hk,hl,inc,sz,fw⟩ := advance v i j hi hj len fit more
    simp only [e,bind_ok]
    exact mergeWalk left right B finish body advance stop w k l hk hl (by omega) fw
  · simp only [stop v i j (by omega) (by omega),bind_ok]
    exact ⟨v,rfl,by omega,fit⟩
termination_by (left+right)-(i.val+j.val)
decreasing_by omega

def pick (L R : Aeneas.Std.Slice (M × C)) (i j : Usize) (o : Order) : Result Ordering :=
  if i = L.len then ok .lt else if j = R.len then ok .gt else do
    let (a,_) ← L.index_usize i
    let (b,_) ← R.index_usize j
    monomial.Monomial.compare a b o

theorem pickOk (arity : n ≤ 2^32) (L R : Aeneas.Std.Slice (M × C)) (i j : Usize) (o : Order)
    (hi : i.val ≤ L.val.length) (hj : j.val ≤ R.val.length)
    (more : i.val+j.val < L.val.length+R.val.length)
    (ml : ∀ t ∈ L.val, validMonomial n t.1) (mr : ∀ t ∈ R.val, validMonomial n t.1) :
    ∃ c, pick L R i j o = ok c ∧ (c ≠ .lt → i.val < L.val.length) ∧ (c ≠ .gt → j.val < R.val.length) := by
  unfold pick
  split
  · exact ⟨.lt,rfl,by simp,by intro; scalar_tac⟩
  split
  · exact ⟨.gt,rfl,by intro; scalar_tac,by simp⟩
  have il : i.val < L.val.length := by scalar_tac
  have jr : j.val < R.val.length := by scalar_tac
  obtain ⟨c,h⟩ := compareSuccess arity o (ml _ (List.getElem_mem il)) (mr _ (List.getElem_mem jr))
  refine ⟨c,?_,fun _ => il,fun _ => jr⟩
  simp only [sliceGet L i il,sliceGet R j jr,bind_ok,uncurry,h]

theorem pushFits {B : C → Prop} {v : Vec (M × C)} (room : v.val.length < Usize.max)
    (fit : FitsTerms B v.val) (t : M × C) (ht : B t.2) :
    ∃ w, v.push t = ok w ∧ w.val.length ≤ v.val.length+1 ∧ FitsTerms B w.val := by
  obtain ⟨w,h,e⟩ := returns (alloc.vec.Vec.push_spec v t room)
  exact ⟨w,h,by simp [e],by rw [e]; exact List.forall_mem_append.mpr ⟨fit, by simpa using ht⟩⟩

theorem roomAdd (a b : Usize) (size : a.val+b.val ≤ Usize.max) : ∃ c, a+b = ok c := by
  have s : (a+b : Result Usize) ⦃ _ => True ⦄ := by step
  obtain ⟨c,h,_⟩ := returns s; exact ⟨c,h⟩

end Verin.Verified.Poly.Multivariate
