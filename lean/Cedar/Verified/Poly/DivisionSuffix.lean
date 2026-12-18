module
public import Cedar.Verified.Poly.RationalSearch
import all Cedar.Verified.Poly.DivisionTrace

/-! A backwards loop invariant. Each call appends canonical suffixes to
    arbitrary initial buffers. A quotient term is bounded *after* adding
    its divisor's leading power. This lets us prepend to one row without
    comparing quotient terms belonging to different divisors. -/
@[expose] public section
namespace Cedar.Verified.Poly.Multivariate
variable {C R : Type} [CommRing R] {n : Nat} {o : Order}
  {read : C → R} {good : C → Prop} {eligible : R → R → Prop}
  {ds : List (Polynomial n R)} {f g : Polynomial n R}
  {qs final : List (List (M × C))} {r rem : List (M × C)}

def Below (o : Order) (f : Polynomial n R) (x : Power n) :=
  ∃ y ∈ f.support, x = y ∨ lt o x y

def Suffix (read : C → R) (good : C → Prop) (eligible : R → R → Prop) (o : Order)
    (ds : List (Polynomial n R)) (f : Polynomial n R) (qs : List (List (M × C)))
    (r : List (M × C)) (final : List (List (M × C))) (rem : List (M × C)) :=
  ∃ (us : List (List (M × C))) (v : List (M × C)), us.length = ds.length ∧
    final = qs.zipWith (· ++ ·) us ∧ rem = r ++ v ∧
    DivisionTrace eligible o ds f (us.map (sparse read n)) (sparse read n v) ∧
    canonical read good n o v ∧ (∀ t ∈ v, Below o f (power n t.1)) ∧
    ∀ j (hj : j < ds.length) (hu : j < us.length), canonical read good n o us[j] ∧
      ∀ k, leading o ds[j] k → ∀ t ∈ us[j], Below o f (power n t.1 + k)

theorem Suffix.done (l : qs.length = ds.length) :
    Suffix read good eligible o ds 0 qs r qs r := by
  refine ⟨List.replicate ds.length [], [], by simp, ?_, by simp, ?_, by simp [canonical], by simp, ?_⟩
  · apply List.ext_getElem <;> simp [l]
  · simpa [sparse] using (DivisionTrace.done (eligible := eligible) (o := o) (ds := ds))
  · simp [canonical]

private theorem Below.strict {x m : Power n} (h : Below o g x)
    (ltg : ∀ j ∈ g.support, lt o j m) : lt o x m := by
  obtain ⟨y,hy,e|l⟩ := h
  · exact e ▸ ltg y hy
  · exact lt_transitive l (ltg y hy)

private theorem prepend {t : M × C} (can : canonical read good n o r)
    (hm : validMonomial n t.1) (hc : good t.2) (nz : read t.2 ≠ 0)
    (less : ∀ u ∈ r, lt o (power n u.1) (power n t.1)) : canonical read good n o (t :: r) := by
  exact ⟨List.forall_mem_cons.mpr ⟨⟨hm,hc,nz⟩,can.1⟩,List.pairwise_cons.mpr ⟨less,can.2⟩⟩

theorem Suffix.move (t : M × C) (hm : validMonomial n t.1) (hc : good t.2)
    (hf : leading o f (power n t.1)) (eq : f.coeff (power n t.1) = read t.2)
    (skip : ∀ d ∈ ds, ¬ canReduce eligible o f (power n t.1) d)
    (tail : Suffix read good eligible o ds (f - MvPolynomial.monomial (power n t.1) (f.coeff (power n t.1)))
      qs (r ++ [t]) final rem) : Suffix read good eligible o ds f qs r final rem := by
  obtain ⟨us,v,l,a,b,tr,can,bd,rows⟩ := tail
  refine ⟨us,t::v,l,a,by simpa using b,?_,prepend can hm hc ?_ ?_,?_,?_⟩
  · have h := DivisionTrace.move _ _ _ _ hf skip tr
    rw [eq,add_comm] at h; exact h
  · rw [← eq]; exact MvPolynomial.mem_support_iff.mp hf.1
  · exact fun u hu => (bd u hu).strict (moveHead hf)
  · intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact ⟨_,hf.1,.inl rfl⟩
    · exact ⟨_,hf.1,.inr ((bd u hu).strict (moveHead hf))⟩
  · intro j hj hu
    obtain ⟨c,d⟩ := rows j hj hu
    exact ⟨c,fun k hk u h => ⟨_,hf.1,.inr ((d k hk u h).strict (moveHead hf))⟩⟩

private theorem unshift {a b k : Power n} (h : lt o (a+k) (b+k)) : lt o a b := by
  have shift (x : Power n) : degree (x+k) = degree x + degree k := by simp [degree,Finset.sum_add_distrib]
  cases o <;> simpa [lt,shift,lexLT,grevlexTieLT] using h

theorem Suffix.reduce (i : Fin ds.length) (t : M × C) (hm : validMonomial n t.1) (hc : good t.2)
    {m k : Power n} (hf : leading o f m) (hg : leading o ds[i.val] k)
    (skip : ∀ j : Fin ds.length, j < i → ¬ canReduce eligible o f m ds[j.val])
    (e : power n t.1 + k = m) (el : eligible (ds[i.val].coeff k) (f.coeff m))
    (eq : read t.2 * ds[i.val].coeff k = f.coeff m)
    (tail : Suffix read good eligible o ds (f - MvPolynomial.monomial (power n t.1) (read t.2) * ds[i.val])
      (qs.modify i.val (· ++ [t])) r final rem) : Suffix read good eligible o ds f qs r final rem := by
  obtain ⟨us,v,l,a,b,tr,can,bd,rows⟩ := tail
  have dec := reduceHead hf hg e eq
  refine ⟨us.modify i.val (t :: ·),v,by simp [l],?_,b,?_,can,?_,?_⟩
  · rw [a]; apply List.ext_getElem
    · simp
    · intro j hj hj'
      simp only [List.getElem_zipWith,List.getElem_modify]
      split <;> simp
  · have h := DivisionTrace.reduce _ _ _ i _ _ _ _ hf hg skip e el eq tr
    convert h using 1
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      simp only [List.getElem_map,List.getElem_modify]
      split <;> simp [sparse,add_comm]
  · exact fun u hu => ⟨_,hf.1,.inr ((bd u hu).strict dec)⟩
  · intro j hj hu
    obtain ⟨c,d⟩ := rows j hj (by omega)
    rw [List.getElem_modify]
    split
    · rename_i same; subst j
      refine ⟨prepend c hm hc ?_ ?_,?_⟩
      · intro z; exact MvPolynomial.mem_support_iff.mp hf.1 (by rw [← eq,z,zero_mul])
      · intro u hu
        apply unshift (k := k); rw [e]; exact (d k hg u hu).strict dec
      · intro k' hk u h
        have := leadingUnique hk hg; subst k'
        rcases List.mem_cons.mp h with rfl|h
        · exact ⟨_,hf.1,.inl e⟩
        · exact ⟨_,hf.1,.inr ((d k hg u h).strict dec)⟩
    · exact ⟨c,fun k hk u h => ⟨_,hf.1,.inr ((d k hk u h).strict dec)⟩⟩

theorem Suffix.start (h : Suffix read good eligible o ds f (List.replicate ds.length []) [] final rem) :
    (∀ row ∈ final, canonical read good n o row) ∧ canonical read good n o rem ∧
    DivisionTrace eligible o ds f (final.map (sparse read n)) (sparse read n rem) := by
  obtain ⟨us,v,l,a,b,tr,can,_,rows⟩ := h
  have eu : final = us := by
    rw [a]; apply List.ext_getElem <;> simp [l]
  rw [eu,b,List.nil_append]
  refine ⟨?_,can,tr⟩
  intro row hr
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hr
  exact (rows j (by omega) hj).1

end Cedar.Verified.Poly.Multivariate
