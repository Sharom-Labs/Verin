module
public import Cedar.Verified.Checking.Derivative.Identity
public import Mathlib.Analysis.Calculus.Deriv.Prod
import all Cedar.Verified.Checking.Gaussian
import all Cedar.Verified.Checking.Euler.Identity
import all Cedar.Verified.Checking.Claim.Identity
import all Cedar.Extracted.Checking.Gaussian

/-! All entries of a first-derivative matrix. A cell's environment puts its
own differentiation variable at slot one. In particular no hypothesis about
the value of the derivative, or the regularity of the answer, is needed. -/
@[expose] public noncomputable section
open Aeneas Std Result cedar_checking.core.derivative
namespace Cedar.Verified.Checking.Derivative
open Euler Returned Claim Filter Topology
variable {run : Poly.Exec}

def entries : Grid → List Partial
  | .End => []
  | .More p g => p :: entries g

private theorem noCuts {n : Needs} (h : cut_free n = ok true) (args : ℕ → ℂ) :
    discharged args n := by
  induction n with
  | None => trivial
  | Slit => rw [cut_free.eq_def] at h; simp at h
  | Both a b ia ib =>
    rw [cut_free.eq_def] at h
    obtain ⟨x,hx,h⟩ := splitBind h
    cases x <;> simp at h
    exact ⟨ia hx, ib h⟩

/-- The analytic content of one accepted coordinate. -/
def Correct (p : Partial) := ∀ ρ args, Canonical p.scale → valid ρ args p.source →
    legalSide p.answer → domain ρ p.source →
    (∀ᶠ z in 𝓝 (ρ 1), domain (vary ρ z) p.source) ∧
    ∃ y, states ρ p.answer y ∧ HasDerivAt (fun z => eval (vary ρ z) p.source) y (ρ 1)

private theorem cells_sound {g : Grid} {n : Usize} (h : cells g n run = ok (.Ok true)) :
    (entries g).length = n.val ∧ ∀ p ∈ entries g, Correct p := by
  induction g generalizing n with
  | End => rw [cells.eq_def] at h; simp at h; subst n; simp [entries]
  | More p g ih =>
    rw [cells.eq_def] at h
    simp only at h
    split at h
    · simp at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    pair_return need,hn from h
    cases need with
    | none => simp at h
    | some a =>
      simp only at h
      obtain ⟨b,hb,h⟩ := splitBind h
      cases b <;> simp only [ite_true,ite_false,Bool.false_eq_true] at h
      · simp at h
      obtain ⟨k,hk,h⟩ := splitBind h
      obtain ⟨sz,rest⟩ := ih h
      rw [entries,List.length_cons,sz,List.forall_mem_cons]
      refine ⟨?_,?_,rest⟩
      · have sub := UScalar.sub_equiv n 1#usize
        rw [hk] at sub
        have := sub.2.1
        scalar_tac
      · intro ρ args vd v va hd
        exact derivative_sound vd v va hn (noCuts hb args) hd

theorem grid_sound {r c : Usize} {g : Grid} (h : grid r c g run = ok (.Ok true)) :
    (entries g).length = r.val * c.val ∧ ∀ p ∈ entries g, Correct p := by
  simp only [grid,lift,bind_ok] at h
  split at h
  · simp at h
  split at h
  · simp at h
  have eq := Usize.checked_mul_bv_spec r c
  cases he : Usize.checked_mul r c with
  | some n =>
    rw [he] at eq h
    exact ⟨(cells_sound h).1.trans eq.2.1, (cells_sound h).2⟩
  | none => simp [he] at h

variable {r c : Usize} {g : Grid}

/-- Decoder contract, at a point of the original domain. It binds each
row-major offset to the correct one-variable slice and answer relation.
It does not assume that an answer exists, that the slice is locally defined,
or even that the grid is long enough to contain this coordinate. -/
def Presents (r c : Usize) (g : Grid) (atPoint : Fin c.val → ℂ)
    (slice : Fin r.val → Fin c.val → ℂ → ℂ)
    (answer : Fin r.val → Fin c.val → ℂ → Prop) : Prop :=
  ∀ i j p, (entries g)[i.val * c.val + j.val]? = some p →
    ∃ ρ args, Canonical p.scale ∧ valid ρ args p.source ∧ legalSide p.answer ∧
      domain ρ p.source ∧ ρ 1 = atPoint j ∧
      (∀ z, domain (vary ρ z) p.source → slice i j z = eval (vary ρ z) p.source) ∧
      (∀ y, states ρ p.answer y → answer i j y)

private theorem all_partials {x : Fin c.val → ℂ} {f : Fin r.val → Fin c.val → ℂ → ℂ}
    {a : Fin r.val → Fin c.val → ℂ → Prop}
    (h : grid r c g run = ok (.Ok true)) (read : Presents r c g x f a) :
    ∀ i j, ∃ y, a i j y ∧ HasDerivAt (f i j) y (x j) := by
  obtain ⟨sz,good⟩ := grid_sound h
  intro i j
  have bound : i.val * c.val + j.val < (entries g).length := by
    rw [sz]
    exact (Nat.add_lt_add_left j.isLt _).trans_le
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt)
  obtain ⟨ρ,args,vd,v,va,hd,pt,source,answer⟩ :=
    read i j _ (List.getElem?_eq_getElem bound)
  obtain ⟨near,y,hy,der⟩ := good _ (List.getElem_mem bound) ρ args vd v va hd
  refine ⟨y,answer y hy,?_⟩
  rw [← pt]
  exact der.congr_of_eventuallyEq (near.mono source)

/-- The entire Jacobian, in the declared column order, with no missing
entries. Column j differentiates along the line varying only coordinate j. -/
theorem jacobian_sound {x : Fin c.val → ℂ} {f : (Fin c.val → ℂ) → Fin r.val → ℂ}
    {a : Fin r.val → Fin c.val → ℂ → Prop}
    (h : grid r c g run = ok (.Ok true))
    (read : Presents r c g x (fun i j z => f (Function.update x j z) i) a) :
    ∃ J : Fin r.val → Fin c.val → ℂ, (∀ i j, a i j (J i j)) ∧
      ∀ i j, HasDerivAt (fun z => f (Function.update x j z) i) (J i j) (x j) := by
  choose J value partials using all_partials h read
  exact ⟨J,value,partials⟩

/-- When all slots name the same variable we obtain a derivative of the
matrix-valued function itself, in the product norm. -/
theorem matrix_derivative_sound {x : ℂ} {f : ℂ → Fin r.val → Fin c.val → ℂ}
    {a : Fin r.val → Fin c.val → ℂ → Prop}
    (h : grid r c g run = ok (.Ok true))
    (read : Presents r c g (fun _ => x) (fun i j z => f z i j) a) :
    ∃ D : Fin r.val → Fin c.val → ℂ, (∀ i j, a i j (D i j)) ∧ HasDerivAt f D x := by
  choose D value partials using all_partials h read
  exact ⟨D,value,hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (partials i)⟩
end Cedar.Verified.Checking.Derivative
