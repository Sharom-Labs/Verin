module
public import Cedar.Verified.Checking.Bareiss.Determinant
public import Cedar.Verified.Checking.Identity.Division
import Cedar.Verified.Checking.Storage
import all Cedar.Verified.Checking.Identity.Representation

/-! Relate the extracted row-major operations to matrices of Gaussian
    polynomials. Each division contributes its proved multiplication equation. -/
@[expose] public noncomputable section
open Aeneas Std Result cedar_checking.core.bareiss cedar_checking.core.identity
namespace Cedar.Verified.Checking.Bareiss
open Identity Returned
open Poly (Exec)
open Poly.Multivariate (Order)
open Cedar.Verified.Checking.Dense (plus times vecRead offset pushOk)

variable {n k : ℕ} {o : Order} {a : Square} {run : Exec}

abbrev SquareOver (n k : ℕ) := Matrix (Fin k) (Fin k) (GPoly n)

def Filled (o : Order) (xs : List GaussianPolynomial) (count : ℕ) (A : SquareOver n k) :=
  xs.length = count ∧ ∀ i j, i.val * k + j.val < count →
    ∃ x, xs[i.val * k + j.val]? = some x ∧ Represents n o x (A i j)

structure Stores (o : Order) (a : Square) (A : SquareOver n k) : Prop where
  size : a.size.val = k
  data : Filled o a.entries.val (k * k) A

theorem subNat {a b c : Usize} (h : (a - b : Result Usize) = ok c) :
    c.val = a.val - b.val := by
  have e := UScalar.sub_equiv a b; rw [h] at e; have := e.2.1; omega

theorem Stores.read {A : SquareOver n k} (ha : Stores o a A) {i j : Usize} {x : GaussianPolynomial}
    (hi : i.val < k) (hj : j.val < k) (h : a.at i j = ok x) :
    Represents n o x (A ⟨_,hi⟩ ⟨_,hj⟩) := by
  unfold Square.at at h
  obtain ⟨t,ht,h⟩ := splitBind h
  obtain ⟨s,hs,h⟩ := splitBind h
  have e : s.val = i.val * k + j.val := by rw [plus hs, times ht, ha.size]
  obtain ⟨y,hy,vy⟩ := ha.data.2 ⟨_,hi⟩ ⟨_,hj⟩ (offset _ _)
  change a.entries.val[i.val * k + j.val]? = some y at hy
  rw [← e, List.getElem?_eq_some_iff] at hy
  obtain ⟨bound,rfl⟩ := hy
  rw [vecRead _ _ bound] at h; simp at h; subst x; exact vy

/-- The returned index is a nonzero pivot, or the whole column is zero. -/
theorem pivotOk {A : SquareOver n (k + 1)} (ha : Stores o a A) {r : Usize}
    (h : pivot a = ok r) :
    if hr : r.val < k + 1 then A ⟨_,hr⟩ 0 ≠ 0 else r.val = k + 1 ∧ ∀ i, A i 0 = 0 := by
  unfold pivot pivot_loop at h
  let Inv (i : Usize) := i.val ≤ k + 1 ∧ ∀ j : Fin (k + 1), j.val < i.val → A j 0 = 0
  refine loopOk (pivot_loop.body a) (fun i out => out = r → Inv i → _) ?_ ?_ _ _ h rfl ?_
  · intro i out hd eout ⟨le, prior⟩
    subst out
    simp only [pivot_loop.body] at hd
    split at hd
    · rename_i live
      have hi : i.val < k + 1 := by rw [← ha.size]; exact live
      obtain ⟨x,hx,hd⟩ := splitBind hd
      have ex := ha.read hi (by simp) hx
      simp only [pairZero ex.1, ex.2, bind_ok, decide_eq_true_eq] at hd
      split at hd
      · obtain ⟨_,_,hd⟩ := splitBind hd; simp at hd
      · rename_i nz; simp at hd; subst r; rwa [dite_eq_left hi]
    · rename_i stop
      simp at hd; subst r
      have e : i.val = k + 1 := by
        change ¬i.val < a.size.val at stop
        rw [ha.size] at stop
        omega
      rw [dite_eq_right (by omega)]
      exact ⟨e, fun j => prior j (by rw [e]; exact j.isLt)⟩
  · intro i j out hc ih eout ⟨le, prior⟩
    subst out
    simp only [pivot_loop.body] at hc
    split at hc
    · rename_i live
      have hi : i.val < k + 1 := by rw [← ha.size]; exact live
      obtain ⟨x,hx,hc⟩ := splitBind hc
      have ex := ha.read hi (by simp) hx
      simp only [pairZero ex.1, ex.2, bind_ok, decide_eq_true_eq] at hc
      split at hc
      · rename_i zero
        obtain ⟨t,ht,hc⟩ := splitBind hc; simp at hc; subst j
        have step : t.val = i.val + 1 := plus ht
        apply ih rfl
        refine ⟨by omega, fun p hp => ?_⟩
        by_cases same : p.val = i.val
        · rw [show p = (⟨i.val,hi⟩ : Fin (k + 1)) from Fin.ext same]; exact zero
        · exact prior p (by omega)
      · simp at hc
    · simp at hc
  · simp [Inv]

def Previous (n : ℕ) (o : Order) (p : Option GaussianPolynomial) :=
  ∀ x, p = some x → Valid n o x ∧ poly n x ≠ 0

def divisor (n : ℕ) : Option GaussianPolynomial → GPoly n
  | none => 1
  | some x => poly n x

theorem divisor_ne {p : Option GaussianPolynomial} (h : Previous n o p) : divisor n p ≠ 0 := by
  cases p with
  | none => exact one_ne_zero
  | some x => exact (h x rfl).2

set_option maxHeartbeats 800000 in
theorem entryOk {A : SquareOver n (k + 1)} (ha : Stores o a A)
    {row i j : Usize} (hr : row.val < k + 1) (hi : i.val < k + 1) (hj : j.val < k + 1)
    (ipos : i.val ≠ 0) {prev : Option GaussianPolynomial} (hp : Previous n o prev)
    {x : GaussianPolynomial} (h : entry a row i j prev run = ok (.Ok x)) :
    let S := A.submatrix (Equiv.swap 0 (⟨_,hr⟩ : Fin (k + 1))) id
    Valid n o x ∧ divisor n prev * poly n x =
      A ⟨_,hr⟩ 0 * S ⟨_,hi⟩ ⟨_,hj⟩ - S ⟨_,hi⟩ 0 * A ⟨_,hr⟩ ⟨_,hj⟩ := by
  let source : Usize := if i = row then 0#usize else i
  have hs : source.val < k + 1 := by unfold source; split <;> simp_all
  have swap : Equiv.swap 0 (⟨_,hr⟩ : Fin (k + 1)) ⟨_,hi⟩ = ⟨_,hs⟩ := by
    by_cases e : i = row
    · subst i; simp [source]
    · have ne : (⟨i.val,hi⟩ : Fin (k + 1)) ≠ ⟨row.val,hr⟩ := by
        intro v; apply e; exact UScalar.eq_of_val_eq (congrArg (fun t : Fin (k + 1) => t.val) v)
      rw [Equiv.swap_apply_of_ne_of_ne (by simpa using ipos) ne]; simp [source,e]
  simp only [Matrix.submatrix, Matrix.of_apply, swap, id_eq]
  simp only [entry, ← show ok source = (if i = row then ok 0#usize else ok i) by
    unfold source; split <;> rfl, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨p,hp',h⟩ := splitBind h
  obtain ⟨v,hv,h⟩ := splitBind h
  pair_return d,hd from h
  obtain ⟨q,hq,h⟩ := splitBind h
  obtain ⟨w,hw,h⟩ := splitBind h
  pair_return c,hc from h
  pair_return t,ht from h
  have ep := ha.read hr (by simp) hp'
  change Represents n o p (A ⟨row.val,hr⟩ 0) at ep
  have ev := ha.read hs hj hv
  have eq := ha.read hs (by simp) hq
  change Represents n o q (A ⟨source.val,hs⟩ 0) at eq
  have ew := ha.read hr hj hw
  have ed := Identity.multiply ep.1 ev.1 hd
  have ec := Identity.multiply eq.1 ew.1 hc
  have et := Identity.subtract ed.1 ec.1 ht
  rw [ed.2,ec.2,ep.2,ev.2,eq.2,ew.2] at et
  cases prev with
  | none => simp at h; subst x; simpa [divisor,Represents] using et
  | some v =>
    obtain ⟨valid,_,div⟩ := divideExact et.1 (hp v rfl).1 h
    exact ⟨valid, by rw [divisor,mul_comm,← div,et.2]⟩

end Cedar.Verified.Checking.Bareiss
