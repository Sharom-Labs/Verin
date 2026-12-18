module
public import Cedar.Verified.Checking.Bareiss.Storage
import Cedar.Verified.Checking.Storage

/-! The signed recursive answer, multiplied by the incoming pivot to the
    power `size - 1`, is the determinant of the current matrix. -/
@[expose] public noncomputable section
open Aeneas Std Result cedar_checking.core.bareiss cedar_checking.core.identity
namespace Cedar.Verified.Checking.Bareiss
open Identity Returned
open Poly (Exec)
open Poly.Multivariate (Order)
open Cedar.Verified.Checking.Dense (plus times pushOk)

variable {n k : ℕ} {o : Order} {a : Square} {run : Exec}

theorem filled_push {A : SquareOver n k} {xs ys : alloc.vec.Vec GaussianPolynomial}
    {k₀ : ℕ} {x : GaussianPolynomial} {i j : Fin k}
    (f : Filled o xs.val k₀ A) (p : alloc.vec.Vec.push xs x = ok ys)
    (pos : i.val * k + j.val = k₀) (valid : Represents n o x (A i j)) :
    Filled o ys.val (k₀ + 1) A := by
  rw [pushOk p]
  refine ⟨by simp [f.1], ?_⟩
  intro u v uv
  by_cases small : u.val * k + v.val < k₀
  · obtain ⟨y,hy,vy⟩ := f.2 u v small
    exact ⟨y, by rwa [List.getElem?_append_left (by rwa [f.1])], vy⟩
  · have e : u.val * k + v.val = k₀ := by omega
    have ej : v.val = j.val := by
      have h := congrArg (· % k) (e.trans pos.symm)
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt j.isLt] using h
    have ei : u.val = i.val := by
      have h : u.val * k = i.val * k := by omega
      exact Nat.eq_of_mul_eq_mul_right (by have := j.isLt; omega) h
    cases Fin.ext ei; cases Fin.ext ej
    exact ⟨x, by simp [e, ← f.1], valid⟩

set_option maxHeartbeats 1200000 in
/-- Successful tabulation of the trailing matrix gives precisely the
    entrywise Bareiss equations, even when the previous pivot is not a unit. -/
theorem trailingOk {A : SquareOver n (k + 2)} (ha : Stores o a A) {r : Usize}
    (hr : r.val < k + 2) {prev : Option GaussianPolynomial} (hp : Previous n o prev)
    {b : Square} (h : trailing a r prev run = ok (.Ok b)) :
    ∃ B : SquareOver n (k + 1), Stores o b B ∧
      let A' := A.submatrix (Equiv.swap 0 (⟨_,hr⟩ : Fin (k + 2))) id
      ∀ i j, divisor n prev * B i j = A' 0 0 * A' i.succ j.succ - A' i.succ 0 * A' 0 j.succ := by
  classical
  unfold trailing at h
  obtain ⟨s,hs,h⟩ := splitBind h
  obtain ⟨count,hc,h⟩ := splitBind h
  have es : s.val = k + 1 := by rw [subNat hs,ha.size]; rfl
  have ec : count.val = (k + 1) * (k + 1) := by rw [times hc,es]
  let A' := A.submatrix (Equiv.swap 0 (⟨_,hr⟩ : Fin (k + 2))) id
  have pivotEq : A' 0 0 = A ⟨_,hr⟩ 0 := by simp [A', Matrix.submatrix]
  let Raw (i j : Fin (k + 1)) := A' 0 0 * A' i.succ j.succ - A' i.succ 0 * A' 0 j.succ
  -- Choose the unique quotient when it exists. The loop establishes
  -- existence for every entry it actually stores.
  let B : SquareOver n (k + 1) := fun i j =>
    if e : ∃ q, divisor n prev * q = Raw i j then e.choose else 0
  have quotient (i j : Fin (k + 1)) (q : GPoly n) (e : divisor n prev * q = Raw i j) : B i j = q := by
    have existsQ : ∃ q, divisor n prev * q = Raw i j := ⟨q,e⟩
    unfold B; rw [dite_eq_left existsQ]
    exact mul_left_cancel₀ (divisor_ne hp) (existsQ.choose_spec.trans e.symm)
  let Inv (p : alloc.vec.Vec GaussianPolynomial × Usize) :=
    p.2.val ≤ count.val ∧ Filled o p.1.val p.2.val B ∧
      ∀ i j : Fin (k + 1), i.val * (k + 1) + j.val < p.2.val →
        divisor n prev * B i j = Raw i j
  unfold trailing_loop at h
  refine loopOk (fun p => trailing_loop.body a.size a.entries r prev run s count p.1 p.2)
    (fun p out => out = .Ok b → Inv p → _) ?_ ?_ _ _ h rfl ?_
  · rintro ⟨xs,l⟩ _ hd rfl ⟨le, f, equations⟩
    simp only [trailing_loop.body,core.result.Result.Insts.CoreOpsTry.branch] at hd
    split at hd
    · obtain ⟨_,_,hd⟩ := splitBind hd
      obtain ⟨_,_,hd⟩ := splitBind hd
      obtain ⟨_,_,hd⟩ := splitBind hd
      obtain ⟨_,_,hd⟩ := splitBind hd
      obtain ⟨t,_,hd⟩ := splitBind hd
      cases t <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hd
      obtain ⟨_,_,hd⟩ := splitBind hd
      obtain ⟨_,_,hd⟩ := splitBind hd; simp at hd
    · rename_i stop
      simp at hd; subst b
      have eq : l.val = (k + 1) * (k + 1) := by dsimp at le; scalar_tac
      rw [eq] at f
      exact ⟨B, ⟨es,f⟩, fun i j => equations i j (eq ▸ Dense.offset i j)⟩
  · rintro ⟨xs,l⟩ ⟨ys,d⟩ _ hc ih rfl ⟨le,f,equations⟩
    simp only [trailing_loop.body,core.result.Result.Insts.CoreOpsTry.branch] at hc
    split at hc
    · rename_i more
      have nz : s.val ≠ 0 := by omega
      obtain ⟨i,di,ei⟩ := UScalar.div_spec l nz
      rw [di,bind_ok] at hc
      obtain ⟨u,hu,hc⟩ := splitBind hc
      obtain ⟨j,dj,hc⟩ := splitBind hc
      have ej := post (UScalar.rem_spec l nz) dj
      obtain ⟨v,hv,hc⟩ := splitBind hc
      obtain ⟨result,hx,hc⟩ := splitBind hc
      cases result <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hc
      rename_i x
      obtain ⟨w,hw,hc⟩ := splitBind hc
      obtain ⟨t,ht,hc⟩ := splitBind hc
      simp at hc; obtain ⟨rfl,rfl⟩ := hc
      have eu : u.val = l.val / (k + 1) + 1 := by rw [plus hu,ei,es]; rfl
      have ev : v.val = l.val % (k + 1) + 1 := by rw [plus hv,ej,es]; rfl
      have bound : l.val < (k + 1) * (k + 1) := by rw [← ec]; exact more
      let I : Fin (k + 1) := ⟨l.val / (k + 1), (Nat.div_lt_iff_lt_mul (by omega)).2 bound⟩
      let J : Fin (k + 1) := ⟨l.val % (k + 1), Nat.mod_lt _ (by omega)⟩
      have pos : I.val * (k + 1) + J.val = l.val := by
        simpa [I,J,mul_comm,add_comm] using Nat.mod_add_div l.val (k + 1)
      have hI : u.val < k + 2 := by have := I.isLt; dsimp [I] at this; omega
      have hJ : v.val < k + 2 := by have := J.isLt; dsimp [J] at this; omega
      have vx := entryOk (i := u) ha hr hI hJ (by rw [eu]; exact Nat.succ_ne_zero _) hp hx
      have eI : (⟨u.val,hI⟩ : Fin (k + 2)) = I.succ := Fin.ext eu
      have eJ : (⟨v.val,hJ⟩ : Fin (k + 2)) = J.succ := Fin.ext ev
      rw [eI,eJ,← pivotEq] at vx
      have eqx : divisor n prev * poly n x = Raw I J := vx.2
      have repr : Represents n o x (B I J) := ⟨vx.1,(quotient I J _ eqx).symm⟩
      have next : t.val = l.val + 1 := plus ht
      apply ih rfl
      refine ⟨by dsimp; scalar_tac, ?_, ?_⟩
      · dsimp only; rw [next]; exact filled_push f hw pos repr
      · intro p q pq
        dsimp at pq
        by_cases earlier : p.val * (k + 1) + q.val < l.val
        · exact equations p q earlier
        · have e : p.val * (k + 1) + q.val = l.val := by omega
          have ep : p.val = I.val := by
            have h := congrArg (· / (k + 1)) e
            simpa [I, Nat.mul_comm p.val, Nat.mul_add_div (by omega : 0 < k + 1), Nat.div_eq_of_lt q.isLt] using h
          have eq' : q.val = J.val := by
            have h := congrArg (· % (k + 1)) e
            simpa [J, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt] using h
          rw [show p = I from Fin.ext ep,show q = J from Fin.ext eq',quotient I J _ eqx]; exact eqx
    · simp at hc
  · refine ⟨by simp, by simp [Filled,alloc.vec.Vec.with_capacity], ?_⟩
    intro i j lt; simp at lt

/-- Decode the accumulated swap parity. -/
def signed (n : ℕ) (x : Signed) : GPoly n :=
  if x.negative then -poly n x.magnitude else poly n x.magnitude

private theorem flip (x : Signed) : signed n {x with negative := !x.negative} = -signed n x := by
  cases x with | mk m s => cases s <;> simp [signed]

set_option maxHeartbeats 1000000 in
private theorem eliminateOk {A : SquareOver n (k + 1)} (ha : Stores o a A)
    {prev : Option GaussianPolynomial} (hp : Previous n o prev) {x : Signed}
    (h : eliminate a prev run = ok (.Ok x)) :
    Valid n o x.magnitude ∧ divisor n prev ^ k * signed n x = A.det := by
  induction k generalizing a prev x with
  | zero =>
    rw [eliminate.eq_1] at h
    have one : a.size = 1#usize := UScalar.eq_of_val_eq ha.size
    rw [ite_eq_left one] at h
    obtain ⟨u,hu,h⟩ := splitBind h
    simp [pairClone] at h; subst x
    have vu := ha.read (by decide) (by decide) hu
    exact ⟨vu.1, by simp [signed, vu.2]⟩
  | succ k ih =>
    rw [eliminate.eq_1] at h
    have notOne : a.size ≠ 1#usize := by
      intro e; have ee := congrArg UScalar.val e
      rw [ha.size] at ee; change k + 2 = 1 at ee; omega
    rw [ite_eq_right notOne] at h
    obtain ⟨r,hr,h⟩ := splitBind h
    have pivot := pivotOk ha hr
    split at h
    · rename_i exhausted
      have bound : ¬r.val < k + 2 := by rw [exhausted,ha.size]; omega
      rw [dite_eq_right bound] at pivot
      obtain ⟨u,hu,h⟩ := splitBind h
      simp [pairClone] at h; subst x
      have vu := ha.read (by simp) (by simp) hu
      exact ⟨vu.1, by simp [signed,vu.2,pivot.2,Matrix.det_eq_zero_of_column_eq_zero 0 pivot.2]⟩
    · rename_i notExhausted
      have bound : r.val < k + 2 := by
        by_contra e; rw [dite_eq_right e] at pivot; exact notExhausted (UScalar.eq_of_val_eq (pivot.1.trans ha.size.symm))
      rw [dite_eq_left bound] at pivot
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
      pair_return b,hb from h
      obtain ⟨p,hp',h⟩ := splitBind h
      pair_return y,hy from h
      obtain ⟨B,hB,entries⟩ := trailingOk ha bound hp hb
      have vp := ha.read bound (by simp) hp'
      have previous : Previous n o (some p) := by
        intro z ez; simp at ez; subst z; exact ⟨vp.1, vp.2.trans_ne pivot⟩
      obtain ⟨valid, answer⟩ := ih hB previous hy
      let S := A.submatrix (Equiv.swap 0 (⟨_,bound⟩ : Fin (k + 2))) id
      have leading : S 0 0 = poly n p := by simp [S, Matrix.submatrix, vp.2]
      have step := trailing_det S B (divisor n prev) (leading.trans_ne (vp.2.trans_ne pivot)) entries
      have exactStep : divisor n prev ^ (k + 1) * signed n y = S.det := by
        rw [leading, ← answer] at step
        change _ * (poly n p ^ k * signed n y) = _ at step
        apply mul_left_cancel₀ (pow_ne_zero k (vp.2.trans_ne pivot))
        simpa only [mul_left_comm] using step
      have parity := swapped_det A (⟨_,bound⟩ : Fin (k + 2))
      change S.det = _ at parity
      split at h
      · rename_i zero; simp at h; subst x
        have rz : (⟨r.val,bound⟩ : Fin (k + 2)) = 0 := Fin.ext (congrArg UScalar.val zero)
        exact ⟨valid, exactStep.trans (by simpa [rz] using parity)⟩
      · rename_i nonzero; simp at h; subst x
        have rz : (⟨r.val,bound⟩ : Fin (k + 2)) ≠ 0 := by
          intro e; apply nonzero; exact UScalar.eq_of_val_eq (congrArg (fun t : Fin (k + 2) => t.val) e)
        refine ⟨valid, ?_⟩
        rw [flip]
        calc
          _ = -(divisor n prev ^ (k + 1) * signed n y) := mul_neg (divisor n prev ^ (k + 1)) (signed n y)
          _ = _ := by rw [exactStep, parity, ite_eq_right rz, neg_neg]

/-- Every successful Bareiss answer is the Mathlib determinant over
    `MvPolynomial (Fin n) ℚ(i)`, in the same coefficient representation. -/
theorem determinant_spec {A : SquareOver n k} (ha : Stores o a A)
    {one : GaussianPolynomial} (hone : Represents n o one 1) {x : Signed}
    (h : determinant a one run = ok (.Ok (some x))) :
    Valid n o x.magnitude ∧ signed n x = A.det := by
  simp only [determinant] at h
  split at h
  · simp at h
  obtain ⟨_,_,h⟩ := splitBind h
  split at h
  · simp at h
  split at h
  · rename_i empty
    have eq : k = 0 := ha.size.symm.trans (congrArg UScalar.val empty)
    subst k
    simp [pairClone] at h; subst x
    exact ⟨hone.1, by simpa [signed] using hone.2⟩
  · rename_i notEmpty
    cases k with
    | zero => exact False.elim (notEmpty (UScalar.eq_of_val_eq ha.size))
    | succ k =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
      pair_return y,hy from h
      simp at h; subst x
      simpa [divisor] using eliminateOk ha (by simp [Previous]) hy

end Cedar.Verified.Checking.Bareiss
