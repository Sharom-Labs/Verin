module
public import Cedar.Verified.Poly.DivisionBuffers
public import Cedar.Verified.Poly.Product
import all Cedar.Verified.Poly.Monomial
import all Cedar.Verified.Poly.Schoolbook

/-! Totality of the extracted monomial operations. The arity bound is
    sufficient for *every* sum of u32 exponents to fit in a u64. -/
public section
namespace Cedar.Verified.Poly.Multivariate
open Aeneas Std Result WP cedar_polynomials.multivariate monomial

theorem returns {α : Type} {x : Result α} {p : α → Prop} (s : x ⦃ p ⦄) : ∃ a, x = ok a ∧ p a := by
  cases x <;> simp [spec_ok,spec_vis,spec_div] at s ⊢
  exact s

theorem advanceIndex (i l : Usize) (h : i < l) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val+1 := nextIndex i l h

private theorem access {n : Nat} {a : M} (ha : validMonomial n a) :
    ∃ l, Monomial.impl.exponents a = ok l ∧ l.val.length = n := by
  suffices ∃ l, Monomial.impl.exponents a = ok l by
    obtain ⟨l,h⟩ := this; exact ⟨l,h,by rw [implExponents h]; exact ha.1⟩
  rcases a with ⟨⟨k,v⟩|v⟩
  · have small : k.val ≤ 7 := ha.2
    simp [Monomial.impl.exponents,lift,core.slice.index.SliceIndexRangeToUsizeSlice.index,small]
  · simp [Monomial.impl.exponents]

private theorem degreeLoop (l : Aeneas.Std.Slice U32) (size : l.val.length ≤ 2^32) (t : U64) (i : Usize)
    (bound : t.val ≤ i.val * (2^32-1)) : ∃ d, Monomial.total_degree_loop l t i = ok d := by
  unfold Monomial.total_degree_loop
  rw [loop]
  simp only [Monomial.total_degree_loop.body]
  split
  · rename_i hi
    have il : i.val < l.val.length := by scalar_tac
    rw [sliceGet _ _ il,bind_ok]
    let x := UScalar.cast .U64 l.val[i.val]
    have xb : x.val ≤ 2^32-1 := by unfold x; scalar_tac
    have spec : (t + x : Result U64) ⦃ u => u.val = t.val + x.val ⦄ := by step; scalar_tac
    obtain ⟨u,hu,eu⟩ := returns spec
    obtain ⟨j,hj,ej⟩ := advanceIndex _ _ hi
    simp only [lift,bind_ok,← show x = UScalar.cast .U64 l.val[i.val] from rfl,hu,hj]
    simpa only [Monomial.total_degree_loop,Monomial.total_degree_loop.body,lift,bind_ok] using degreeLoop l size u j (by omega)
  · exact ⟨t,by simp⟩
termination_by l.val.length - i.val
decreasing_by omega

private theorem lexSuccess (l r : Aeneas.Std.Slice U32) (same : l.val.length = r.val.length) (i : Usize) :
    ∃ d, compare_lexicographic_loop l r i = ok d := by
  unfold compare_lexicographic_loop
  rw [loop]
  simp only [compare_lexicographic_loop.body]
  split
  · rename_i hi
    obtain ⟨j,hj,ej⟩ := advanceIndex _ _ hi
    have il : i.val < l.val.length := by scalar_tac
    have ir : i.val < r.val.length := by omega
    simp only [show i < r.len by scalar_tac,ite_true,sliceGet _ _ il,sliceGet _ _ ir,bind_ok]
    split
    · simp
    split
    · simp
    rw [hj,bind_ok]
    simpa only [compare_lexicographic_loop,compare_lexicographic_loop.body,bind_ok] using lexSuccess l r same j
  · simp [lift]
termination_by l.val.length-i.val
decreasing_by omega

private theorem revSuccess (l r : Aeneas.Std.Slice U32) (d : Ordering) (i : Usize)
    (il : i.val ≤ l.val.length) (ir : i.val ≤ r.val.length) : ∃ e, Monomial.compare_loop l r d i = ok e := by
  unfold Monomial.compare_loop
  rw [loop]
  simp only [Monomial.compare_loop.body]
  split
  · rename_i hi
    cases d with
    | lt | gt => simp
    | eq =>
      have s : (i - 1#usize : Result Usize) ⦃ j => j.val+1 = i.val ⦄ := by step; scalar_tac
      obtain ⟨j,hj,ej⟩ := returns s
      simp only [bind_ok,ite_true,hj,sliceGet l j (by omega),sliceGet r j (by omega)]
      split
      · simpa only [Monomial.compare_loop,Monomial.compare_loop.body,bind_ok] using revSuccess l r .gt j (by omega) (by omega)
      split
      · simpa only [Monomial.compare_loop,Monomial.compare_loop.body,bind_ok] using revSuccess l r .lt j (by omega) (by omega)
      · simpa only [Monomial.compare_loop,Monomial.compare_loop.body,bind_ok] using revSuccess l r .eq j (by omega) (by omega)
  · simp
termination_by i.val
decreasing_by all_goals omega

theorem compareSuccess {n : Nat} (arity : n ≤ 2^32) (o : Order) {a b : M}
    (ha : validMonomial n a) (hb : validMonomial n b) : ∃ d, Monomial.compare a b o = ok d := by
  obtain ⟨l,hl,ll⟩ := access ha
  obtain ⟨r,hr,lr⟩ := access hb
  obtain ⟨x,hx⟩ := degreeLoop l (by omega) 0#u64 0#usize (by simp)
  obtain ⟨y,hy⟩ := degreeLoop r (by omega) 0#u64 0#usize (by simp)
  have lex := lexSuccess l r (by omega) 0#usize
  have rev := revSuccess l r .eq (core.cmp.impls.OrdUsize.min l.len r.len)
    (by rw [min_size]; simp) (by rw [min_size]; simp)
  cases o <;> simp only [Monomial.compare,Monomial.total_degree,hl,hr,bind_ok,hx,hy,lift]
  · exact lex
  · split_ifs <;> first | exact lex | simp
  · split_ifs <;> first | exact rev | simp

private theorem blank (n : Usize) : ∃ p s back, Monomial.zeros n = ok p ∧
    Monomial.exponents_mut p = ok (s,back) ∧ s.val.length = n.val := by
  suffices ∃ p s back, Monomial.zeros n = ok p ∧ Monomial.exponents_mut p = ok (s,back) by
    obtain ⟨p,s,b,h,e⟩ := this; exact ⟨p,s,b,h,e,(zerosBack h e).1⟩
  unfold Monomial.zeros
  split
  · obtain ⟨v,h,_⟩ := returns (alloc.vec.from_elem_global_spec core.clone.CloneU32 0#u32 n (by rfl))
    simp [h,Monomial.exponents_mut,lift,alloc.vec.Vec.deref_mut]
  · rename_i small
    have le : n.val ≤ 7 := by simpa [INLINE] using small
    have cn : (UScalar.cast UScalarTy.U8 n).val = n.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    simp [lift,Monomial.exponents_mut]
    obtain ⟨⟨s,b⟩,hs,_⟩ := returns (Array.index_mut_SliceIndexRangeToUsizeSlice (Aeneas.Std.Array.repeat 7#usize 0#u32)
      ⟨UScalar.cast .Usize (UScalar.cast .U8 n)⟩ (by simp [cn,le]))
    simp [hs]

private theorem mulLoop (back : Aeneas.Std.Slice U32 → M) (l r s : Aeneas.Std.Slice U32)
    (eq : l.val.length = r.val.length) (len : s.val.length = l.val.length)
    (fits : ∀ i, i < l.val.length → entry l.val i + entry r.val i ≤ 2^32-1) (i : Usize) :
    ∃ m, Monomial.multiply_loop back l r s i = ok (.Ok m) := by
  unfold Monomial.multiply_loop
  rw [loop]
  simp only [Monomial.multiply_loop.body]
  split
  · rename_i hi
    have il : i.val < l.val.length := by scalar_tac
    have ir : i.val < r.val.length := by omega
    obtain ⟨j,hj,ej⟩ := advanceIndex _ _ hi
    have ck := U32.checked_add_bv_spec l.val[i.val] r.val[i.val]
    cases he : U32.checked_add l.val[i.val] r.val[i.val] with
    | none =>
      rw [he] at ck
      simp only [U32.max,U32.numBits] at ck
      exact (Nat.not_lt_of_le (by simpa [entry,il,ir] using fits i.val il) ck).elim
    | some z =>
      obtain ⟨u,hu,rfl⟩ := returns (Slice.update_spec s i z (by simp; omega))
      simp only [sliceGet _ _ il,sliceGet _ _ ir,lift,bind_ok,he,hu,hj]
      simpa only [Monomial.multiply_loop,Monomial.multiply_loop.body,lift,bind_ok] using
        mulLoop back l r (s.set i z) eq (by simp [Slice.set_val_eq,len]) fits j
  · simp
termination_by l.val.length-i.val
decreasing_by omega

theorem monomialMultiplySuccess {n : Nat} {a b : M} (ha : validMonomial n a) (hb : validMonomial n b)
    (fits : ∀ i, power n a i + power n b i ≤ 2^32-1) :
    Monomial.multiply a b ⦃ success (fun m => validMonomial n m ∧ power n m = power n a + power n b) ⦄ := by
  obtain ⟨l,hl,ll⟩ := access ha
  obtain ⟨r,hr,lr⟩ := access hb
  obtain ⟨p,s,back,hp,hs,ls⟩ := blank l.len
  obtain ⟨m,hm⟩ := mulLoop back l r s (by omega) ls (by
    intro i hi; specialize fits ⟨i,by omega⟩
    rw [powerEntry,powerEntry,← implExponents hl,← implExponents hr] at fits; exact fits) 0#usize
  have h : Monomial.multiply a b = ok (.Ok m) := by
    have same : l.len = r.len := by scalar_tac
    simp only [Monomial.multiply,hl,hr,bind_ok,← same,bne_self_eq_false,Bool.false_eq_true,ite_false,hp,hs]; exact hm
  rw [h,spec_ok]; exact ⟨m,rfl,monomialMultiply n a b ha hb m h⟩

end Cedar.Verified.Poly.Multivariate
