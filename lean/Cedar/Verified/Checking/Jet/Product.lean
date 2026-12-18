module
public import Cedar.Verified.Checking.Jet.Sparse
import all Cedar.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Filter Topology Asymptotics Aeneas Std Result
open cedar_checking.core.jet cedar_checking.core.gaussian
namespace Cedar.Verified.Checking.Jet
open Returned Identity Derivative
variable {α : Type} {s : Scale α} {a b c r : Sparse} {x y : Mono} {run : Poly.Exec} {k l : Usize}

theorem index_add {a b c : Usize} (h : (a + b : Result Usize) = ok c) :
    c.val = a.val + b.val := by
  have e := UScalar.add_equiv a b; rw [h] at e; exact e.2.1

/-- A multiply-accumulate row discards only terms controlled by the
    strict power cutoff. No order or uniqueness invariant on the list. -/
theorem row_ok (s : Scale α) (vx : Canonical x.scalar) (vb : good b) (va : good a)
    (h : row x b a k run = ok (.Ok c)) :
    good c ∧ Tail s k.val (term s x * val s b + val s a - val s c) := by
  induction b generalizing a with
  | End =>
    rw [row] at h; simp at h; subst c
    exact ⟨va,by simpa [val] using Tail.zero s k.val⟩
  | More y r ih =>
    rw [row] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    obtain ⟨d,hd,h⟩ := splitBind h
    have ed := index_add hd
    split at h
    · obtain ⟨v,e⟩ := ih vb.2 va h
      have high : Tail s k.val (term s x * term s y) :=
        (Tail.mul ⟨_,term_bound s x⟩ ⟨_,term_bound s y⟩).relax (by rw [← ed]; scalar_tac)
      refine ⟨v,?_⟩
      rw [val,mul_add,add_assoc,add_sub_assoc]; exact high.add e
    obtain ⟨l,hl,h⟩ := splitBind h
    obtain ⟨p,hp,h⟩ := splitBind h
    pair_return g,hg from h
    pair_return b,hb from h
    obtain ⟨vg,eg⟩ := mulOk vx vb.1 run hg
    obtain ⟨v,e⟩ := insert_ok s vg va hb
    have et : term s ⟨d,l,p,g⟩ = term s x * term s y := by
      funext t; simp only [term,weight,Pi.mul_apply,Pi.pow_apply,ed,index_add hl,index_add hp,eg,pow_add]; ring
    obtain ⟨w,f⟩ := ih vb.2 v h
    rw [e,et] at f
    exact ⟨w,by rw [val,mul_add]; convert f using 1; abel⟩

theorem product_ok (s : Scale α) (va : good a) (vb : good b) (vr : good r)
    (h : cedar_checking.core.jet.product a b r k run = ok (.Ok c)) :
    good c ∧ Tail s k.val (val s a * val s b + val s r - val s c) := by
  induction a generalizing r with
  | End =>
    rw [cedar_checking.core.jet.product] at h; simp at h; subst c
    exact ⟨vr,by simpa [val] using Tail.zero s k.val⟩
  | More x a ih =>
    rw [cedar_checking.core.jet.product] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    pair_return b,hb from h
    obtain ⟨v,e⟩ := row_ok s va.1 vb vr hb
    obtain ⟨w,f⟩ := ih va.2 v h
    refine ⟨w,?_⟩
    rw [val,add_mul]
    convert e.add f using 1; abel

variable {f g : F α}

theorem multiply (va : good a) (vb : good b)
    (u : Tail s k.val (f - val s a)) (v : Tail s k.val (g - val s b))
    (h : cedar_checking.core.jet.product a b .End k run = ok (.Ok c)) :
    good c ∧ Tail s k.val (f*g - val s c) := by
  obtain ⟨w,e⟩ := product_ok (r := .End) s va vb trivial h
  have bg : Tail s 0 g := by simpa using (v.relax (Nat.zero_le _)).add (bounded s b)
  have left := u.mul bg
  have right := (bounded s a).mul v
  simp only [Nat.zero_add] at right
  refine ⟨w,?_⟩
  simp only [val,add_zero] at e
  convert (left.add right).add e using 1; ring
