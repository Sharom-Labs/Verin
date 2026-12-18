module
public import Cedar.Verified.Checking.Structure.Algebra
import all Cedar.Extracted.Checking.Gaussian
import all Cedar.Verified.Poly.Monomial

@[expose] public noncomputable section
namespace Cedar.Verified.Checking.Structure
open Aeneas Std WP Result cedar_checking.core.identity
open cedar_checking.core.structure
open cedar_polynomials.multivariate
open Poly (Exec Q)
open Poly.Multivariate Returned Identity

variable {n : ℕ} {o : Order} {run : Exec}

/-- A sparse sum of terms with exponent zero in a coordinate is independent
of that coordinate, without any requirement on term order or support. -/
theorem sparse_degree_zero {R : Type} [CommSemiring R] {C : Type} (f : C → R)
    (i : Fin n) {ts : List (M × C)}
    (h : ∀ t ∈ ts, power n t.1 i = 0) :
    (sparse f n ts).degreeOf i = 0 := by
  induction ts with
  | nil => simp [sparse]
  | cons t ts ih =>
    rcases t with ⟨m,c⟩
    have ht := h (m,c) (by simp)
    have ht' : (MvPolynomial.monomial (power n m) (f c)).degreeOf i = 0 := by
      by_cases hc : f c = 0
      · simp [hc]
      · exact (MvPolynomial.degreeOf_monomial_eq _ _ hc).trans ht
    have hr := ih (fun t hm => h _ (List.mem_cons_of_mem _ hm))
    have le := MvPolynomial.degreeOf_add_le i (MvPolynomial.monomial (power n m) (f c)) (sparse f n ts)
    simp only [sparse, ht', hr, _root_.max_self] at le ⊢
    exact Nat.eq_zero_of_le_zero le

theorem increment {i j : Usize} (h : (i + 1#usize : Result Usize) = ok j) :
    j.val = i.val + 1 := by
  have e := UScalar.add_equiv i 1#usize
  rw [h] at e
  exact e.2.1

theorem slice_entry {xs : Aeneas.Std.Slice U32} {i : Usize} {x : U32}
    (h : Aeneas.Std.Slice.index_usize xs i = ok x) : entry xs.val i.val = x.val := by
  unfold Aeneas.Std.Slice.index_usize at h
  rw [Aeneas.Std.Slice.getElem?_Usize_eq] at h
  split at h <;> simp_all [entry]

private theorem independentLoop (ts : Aeneas.Std.Slice (M × Q)) (axis i : Usize) (b : Bool)
    (h : independent_loop ts axis i b = ok true) :
    b = true ∧ ∀ t ∈ ts.val.drop i.val, entry (exponents t.1) axis.val = 0 := by
  unfold independent_loop at h
  rw [loop] at h
  simp only [independent_loop.body] at h
  by_cases hi : i < ts.len
  · by_cases hb : b = true
    · simp only [hi, hb, ite_true, Std.bind_assoc] at h
      obtain ⟨t, ht, h⟩ := splitBind h
      rcases t with ⟨m,c⟩
      change Std.bind (do
        let s ← monomial.Monomial.impl.exponents m
        let e ← Aeneas.Std.Slice.index_usize s axis
        let j ← i + 1#usize
        ok (ControlFlow.cont (j, decide (e = 0#u32)) : ControlFlow (Usize × Bool) Bool)) _ = _ at h
      simp only [Std.bind_assoc] at h
      obtain ⟨s, hs, h⟩ := splitBind h
      obtain ⟨e, he, h⟩ := splitBind h
      obtain ⟨j, hj, h⟩ := splitBind h
      simp only [bind_ok] at h
      have lt : i.val < ts.val.length := by scalar_tac
      have ij := increment hj
      have ih := independentLoop ts axis j _ (by unfold independent_loop; exact h)
      refine ⟨hb, ?_⟩
      rw [List.drop_eq_getElem_cons lt]
      have ht' : ts.val[i.val] = (m,c) := by
        simpa [Aeneas.Std.Slice.index_usize, Aeneas.Std.Slice.getElem?_Usize_eq, lt] using ht
      rw [ht']
      intro t mem
      rcases List.mem_cons.mp mem with rfl | mem
      · have e0 : e = 0#u32 := of_decide_eq_true ih.1
        simpa [implExponents hs,e0] using slice_entry he
      · exact ih.2 t (by rwa [ij])
    · simp [hi,hb] at h
  · have ge : ts.val.length ≤ i.val := by scalar_tac
    simpa [hi,List.drop_eq_nil_of_le ge] using h
termination_by ts.val.length - i.val

decreasing_by omega

private theorem independent_degree {p : QS} {axis : Usize} (i : Fin n) (hi : i.val = axis.val)
    (h : independent p.terms.deref axis = ok true) :
    (qValue n p).degreeOf i = 0 := by
  apply sparse_degree_zero
  intro t ht
  have all := (independentLoop _ _ _ _ h).2
  rw [powerEntry,hi]
  exact all t (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using ht)

private theorem combine_degree {a b : RatPoly n} {i : Fin n}
    (ha : a.degreeOf i = 0) (hb : b.degreeOf i = 0) : (Identity.combine a b).degreeOf i = 0 := by
  have map_le (r : RatPoly n) : (extend r).degreeOf i ≤ r.degreeOf i := by
    unfold extend
    simp only [MvPolynomial.degreeOf_eq_sup]
    exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
  have le := MvPolynomial.degreeOf_add_le i (extend a) (MvPolynomial.C unitI * extend b)
  have mul := MvPolynomial.degreeOf_C_mul_le (extend b) i unitI
  have aa := map_le a
  have bb := map_le b
  simp only [Identity.combine]
  omega

theorem bezout_identity {p q a b one : GaussianPolynomial} (hp : Valid n o p) (hq : Valid n o q)
    (ha : Valid n o a) (hb : Valid n o b) (ho : Represents n o one 1)
    (h : bezout p q a b one run = ok (.Ok true)) :
    poly n p * poly n a + poly n q * poly n b = 1 := by
  simp only [bezout, core.result.Result.Insts.CoreOpsTry.branch] at h
  pair_return x,hx from h
  pair_return y,hy from h
  pair_return z,hz from h
  pair_return r,hr from h
  have vx := Identity.multiply hp ha hx
  have vy := Identity.multiply hq hb hy
  have vz := Identity.add vx.1 vy.1 hz
  have vr := Identity.subtract vz.1 ho.1 hr
  simp only [pairZero vr.1,bind_ok,ok.injEq,core.result.Result.Ok.injEq,decide_eq_true_eq] at h
  rw [vr.2,vz.2,vx.2,vy.2,ho.2,sub_eq_zero] at h
  exact h

theorem bezout_sound {p q a b one : GaussianPolynomial} (hp : Valid n o p) (hq : Valid n o q)
    (ha : Valid n o a) (hb : Valid n o b) (ho : Represents n o one 1)
    (h : bezout p q a b one run = ok (.Ok true)) : IsRelPrime (poly n p) (poly n q) :=
  relative_of_bezout (bezout_identity hp hq ha hb ho h)

theorem local_bezout_sound {p q a b : GaussianPolynomial} {axis : Usize}
    (hp : Valid n o p) (hq : Valid n o q) (ha : Valid n o a) (hb : Valid n o b)
    (h : local_bezout p q a b axis run = ok (.Ok true)) :
    ∃ i : Fin n, i.val = axis.val ∧ Local i (poly n p) (poly n q) := by
  simp only [local_bezout,cedar_checking.cedar_polynomials.multivariate.rational.MultivariateRationalPolynomial.impl.variable_count,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch] at h
  split at h
  · simp at h
  rename_i hn
  have hlt : axis.val < n := by have wn := hp.1.1; scalar_tac
  let i : Fin n := ⟨axis.val,hlt⟩
  pair_return x,hx from h
  pair_return y,hy from h
  pair_return z,hz from h
  have vx := Identity.multiply hp ha hx
  have vy := Identity.multiply hq hb hy
  have vz := Identity.add vx.1 vy.1 hz
  simp only [pairZero vz.1,bind_ok,decide_eq_true_eq] at h
  split at h
  · simp at h
  rename_i hnz
  simp only [cedar_checking.cedar_polynomials.multivariate.rational.MultivariateRationalPolynomial.impl.terms,bind_ok] at h
  obtain ⟨x',hx',h⟩ := splitBind h
  cases x'
  · simp at h
  obtain ⟨_,hy',h⟩ := splitBind h
  simp at h
  refine ⟨i,rfl,poly n a,poly n b,?_⟩
  rw [← vx.2, ← vy.2, ← vz.2]
  exact ⟨hnz,combine_degree (independent_degree i rfl hx') (independent_degree i rfl (by simpa [h] using hy'))⟩

end Cedar.Verified.Checking.Structure
