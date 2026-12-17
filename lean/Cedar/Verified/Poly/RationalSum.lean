module
public import Cedar.Verified.Poly.IntegerSum
@[expose] public section
open Aeneas Std Result WP Polynomial cedar_polynomials.univariate.rational
namespace Cedar.Verified.Poly

set_option maxHeartbeats 700000 in
theorem qZip (x y : QP) {n m : Nat} (hx : Fits (QB n) x.coefficients.val)
    (hy : Fits (QB m) y.coefficients.val) (cap : workspace (n+m+1)) (run : Exec)
    (hr : ready (some run)) (sub : Bool) :
    (if sub then arithmetic.RationalPolynomial.subtract x y run else arithmetic.RationalPolynomial.add x y run)
      ⦃ success (qRep (if sub then qVal x - qVal y else qVal x + qVal y)) ⦄ := by
  let p := if sub then qVal x - qVal y else qVal x + qVal y
  let l := core.cmp.impls.OrdUsize.max x.coefficients.len y.coefficients.len
  have len : l.val = max x.coefficients.val.length y.coefficients.val.length := max_size _ _
  let body := if sub then arithmetic.RationalPolynomial.subtract_loop.body else arithmetic.RationalPolynomial.add_loop.body
  suffices loop (fun (v,i) => body x.coefficients y.coefficients run l v i)
      (alloc.vec.Vec.with_capacity Q l,0#usize) ⦃ success (qRep p) ⦄ by
    cases sub <;> simp [arithmetic.RationalPolynomial.add,arithmetic.RationalPolynomial.subtract,lift] <;> exact this
  apply loop.spec_decr_nat (fun (_,i) => l.val-i.val) (fun (v,i) => i.val ≤ l.val ∧ Builds Normal ratValue p v.val i.val)
  · rintro ⟨v,i⟩ ⟨le,b⟩
    have := b.size
    by_cases lt : i.val < l.val
    · have push (z : Q) (hz : Normal z) (ez : ratValue z = p.coeff i.val) :
          (do let u ← v.push z
              let j ← i + 1#usize
              ok (ControlFlow.cont (u,j) : ControlFlow (Vec Q × Usize) (core.result.Result QP Stop))) ⦃ r =>
              ∃ u j, r = .cont (u,j) ∧ j.val ≤ l.val ∧ Builds Normal ratValue p u.val j.val ∧ l.val-j.val < l.val-i.val ⦄ := by
        step as ⟨w,hw⟩; step as ⟨j,hj⟩
        exact ⟨w,j,rfl,by omega,by rw [hw,hj]; exact b.push hz ez,by omega⟩
      by_cases ia : i.val < x.coefficients.val.length
      · by_cases ib : i.val < y.coefficients.val.length
        · cases sub <;> simp [body,arithmetic.RationalPolynomial.add_loop.body,
            arithmetic.RationalPolynomial.subtract_loop.body,lt,ia,ib]
          all_goals
            step as ⟨a,ha⟩; step as ⟨c,hc⟩; subst a c
          · apply spec_bind (qPlus (hx _ ia) (hy _ ib) run hr cap)
            rintro _ ⟨z,rfl,hz,e⟩
            simp [core.result.Result.Insts.CoreOpsTry.branch]
            apply spec_mono (push z hz.1
              (by simp [p,qVal,inside _ _ _ ia,inside _ _ _ ib,e]))
            rintro _ ⟨_,_,rfl,h⟩; exact h
          · apply spec_bind (qMinus (hx _ ia) (hy _ ib) run hr cap)
            rintro _ ⟨z,rfl,hz,e⟩
            simp [core.result.Result.Insts.CoreOpsTry.branch]
            apply spec_mono (push z hz.1
              (by simp [p,qVal,inside _ _ _ ia,inside _ _ _ ib,e]))
            rintro _ ⟨_,_,rfl,h⟩; exact h
        · have h := push _ (hx _ ia).1 (by cases sub <;> simp [p,qVal,inside _ _ _ ia,outside _ _ _ (Nat.le_of_not_lt ib)])
          cases sub <;> simp [body,arithmetic.RationalPolynomial.add_loop.body,
            arithmetic.RationalPolynomial.subtract_loop.body,lt,ia,ib,qclone]
          all_goals step as ⟨a,ha⟩; subst a; apply spec_mono h; rintro _ ⟨_,_,rfl,h'⟩; exact h'
      · have ib : i.val < y.coefficients.val.length := by omega
        cases sub <;> simp [body,arithmetic.RationalPolynomial.add_loop.body,
          arithmetic.RationalPolynomial.subtract_loop.body,lt,ia,qclone]
        all_goals step as ⟨c,hc⟩; subst c
        · apply spec_mono (push _ (hy _ ib).1 (by simp [p,qVal,inside _ _ _ ib,outside _ _ _ (Nat.le_of_not_lt ia)]))
          rintro _ ⟨_,_,rfl,h⟩; exact h
        · apply spec_bind (rational_negate_spec _ (hy _ ib).1)
          rintro z ⟨⟨hz,e⟩,_⟩
          apply spec_mono (push z hz (by simp [p,qVal,inside _ _ _ ib,outside _ _ _ (Nat.le_of_not_lt ia),e]))
          rintro _ ⟨_,_,rfl,h⟩; exact h
    · have e := b.finish (by intro k hk; cases sub <;> simp [p,qVal,
        outside ratValue x.coefficients.val k (by omega),outside ratValue y.coefficients.val k (by omega)])
      cases sub <;> simp [body,arithmetic.RationalPolynomial.add_loop.body,
          arithmetic.RationalPolynomial.subtract_loop.body,lt]
      all_goals
        apply spec_bind (qNew v b.2.1)
        intro z hz; simp only [spec_ok]; exact ⟨z,rfl,by rwa [e] at hz⟩
  · exact ⟨Nat.zero_le _,start _ _ _⟩

theorem qAdd (x y : QP) {n m : Nat} (hx : Fits (QB n) x.coefficients.val)
    (hy : Fits (QB m) y.coefficients.val) (cap : workspace (n+m+1)) (run : Exec) (hr : ready (some run)) :
    arithmetic.RationalPolynomial.add x y run ⦃ success (qRep (qVal x + qVal y)) ⦄ :=
  qZip x y hx hy cap run hr false

theorem qSubtract (x y : QP) {n m : Nat} (hx : Fits (QB n) x.coefficients.val)
    (hy : Fits (QB m) y.coefficients.val) (cap : workspace (n+m+1)) (run : Exec) (hr : ready (some run)) :
    arithmetic.RationalPolynomial.subtract x y run ⦃ success (qRep (qVal x - qVal y)) ⦄ :=
  qZip x y hx hy cap run hr true

end Cedar.Verified.Poly
