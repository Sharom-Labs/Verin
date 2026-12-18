module
public import Cedar.Verified.Checking.Structure.Quadratic
import all Cedar.Verified.Checking.Structure.Quadratic
import all Cedar.Extracted.Checking.Gaussian
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public noncomputable section
namespace Cedar.Verified.Checking.Structure
open Polynomial

private theorem quadratic_no_root {b c x : ℚ} (h : Irreducible (X^2 + C b * X + C c)) :
    x^2 + b*x + c ≠ 0 := by
  let q : ℚ[X] := X^2 + C b * X + C c
  have deg : q.natDegree = 2 := by simpa [q] using natDegree_quadratic (a := (1 : ℚ)) (b := b) (c := c) one_ne_zero
  have no := (irreducible_iff_roots_eq_zero_of_degree_le_three (p := q) (by omega) (by omega)).mp h
  intro z
  have member := (mem_roots h.ne_zero).mpr (show IsRoot q x by simpa [q,IsRoot] using z)
  change x ∈ q.roots at member
  rw [no] at member
  exact (Multiset.notMem_zero x) member

/-- For this monic even quartic, any rational factorization would produce
one of three quadratic equations with a rational root. This includes
the case with no irreducible reduction modulo any prime. -/
theorem even_quartic_sound (b k : ℚ)
    (hmid : Irreducible (X^2 + C b * X + C k))
    (hsame : ∀ c : ℚ, c*c = k → Irreducible (X^2 + C (b - 2*c))) :
    Irreducible (X^4 + C b * X^2 + C k) := by
  let p : ℚ[X] := X^4 + C b * X^2 + C k
  have lower : (C b * X^2 + C k).natDegree < 4 :=
    (natDegree_add_le _ _).trans_lt (by have := natDegree_C_mul_X_pow_le b 2; simp; omega)
  have ed : p = X^4 + (C b * X^2 + C k) := by simp [p,add_assoc]
  have pd : p.natDegree = 4 := by
    rw [ed, natDegree_add_eq_left_of_natDegree_lt (p := (X : ℚ[X])^4) (by rwa [natDegree_X_pow]),natDegree_X_pow]
  have mp : p.Monic := by
    rw [Monic.def,leadingCoeff,pd]
    simp only [p,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C,ite_false,ite_true,show (4 : ℕ) ≠ 2 by decide,show (4 : ℕ) ≠ 0 by decide,add_zero]
  change Irreducible p
  apply mp.irreducible_iff_natDegree'.mpr
  refine ⟨fun eq => by simp [eq] at pd, ?_⟩
  intro f g mf mg eq range
  rw [Finset.mem_Ioc,pd] at range
  have degrees : f.natDegree + g.natDegree = 4 := by rw [← mf.natDegree_mul mg,eq,pd]
  have no (x : ℚ) : ¬ IsRoot p x := by
    intro h
    apply quadratic_no_root (c := k) (x := x^2) (by simpa using hmid)
    unfold IsRoot p at h
    simp only [eval_add,eval_mul,eval_pow,eval_X,eval_C] at h
    linear_combination h
  have dg : g.natDegree = 1 ∨ g.natDegree = 2 := by omega
  rcases dg with dg|dg
  · obtain ⟨x, hx⟩ := exists_root_of_natDegree_eq_one dg
    exact no x (by rw [← eq]; simp [IsRoot,show g.eval x = 0 from hx])
  have df : f.natDegree = 2 := by omega
  let a := f.coeff 1
  let c := f.coeff 0
  let d := g.coeff 1
  let e := g.coeff 0
  have f2 : f.coeff 2 = 1 := df ▸ mf.coeff_natDegree
  have g2 : g.coeff 2 = 1 := dg ▸ mg.coeff_natDegree
  have zero := congrArg (fun q : ℚ[X] => q.coeff 0) eq
  have one := congrArg (fun q : ℚ[X] => q.coeff 1) eq
  have two := congrArg (fun q : ℚ[X] => q.coeff 2) eq
  have three := congrArg (fun q : ℚ[X] => q.nextCoeff) eq
  have hc : c*e = k := by simpa [p,c,e,mul_coeff_zero,coeff_add,coeff_X_pow,coeff_C_mul_X_pow] using zero
  have hl : c*d+a*e = 0 := by
    simpa [p,a,c,d,e,mul_coeff_one,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C] using one
  have hq : c+a*d+e = b := by
    change (f*g).coeff 2 = (X^4 + C b * X^2 + C k).coeff 2 at two
    rw [coeff_add,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C] at two
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at two
    simpa [a,c,d,e,Finset.sum_range_succ,f2,g2,add_comm,add_left_comm] using two
  have ht : a+d = 0 := by
    rw [mf.nextCoeff_mul mg] at three
    simpa [p,a,d,nextCoeff,df,dg,pd,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C] using three
  have key : a * (e-c) = 0 := by linear_combination hl - c*ht
  rcases mul_eq_zero.mp key with az|ce
  · apply quadratic_no_root (c := k) (x := -c) (by simpa using hmid)
    rw [az,zero_mul,add_zero] at hq
    linear_combination -hc + c*hq
  have ee : e = c := sub_eq_zero.mp ce
  rw [ee] at hc hq
  apply quadratic_no_root (b := 0) (c := b-2*c) (x := a) (by simpa using hsame c hc)
  linear_combination a*ht - hq

/-- Positive and negative square roots suffice in the repeated-constant case. -/
theorem even_quartic_square (b c : ℚ)
    (hmid : Irreducible (X^2 + C b * X + C (c*c)))
    (hp : Irreducible (X^2 + C (b - 2*c)))
    (hm : Irreducible (X^2 + C (b + 2*c))) : Irreducible (X^4 + C b * X^2 + C (c*c)) := by
  apply even_quartic_sound b (c*c) hmid
  intro s eq
  have z : (s-c)*(s+c) = 0 := by linear_combination eq
  rcases mul_eq_zero.mp z with z|z
  · have : s = c := by linarith
    rwa [this]
  · have : s = -c := by linarith
    rwa [this, mul_neg, sub_neg_eq_add]

/-- If the constant is nonsquare the two quadratic factors cannot have
matching constant terms. -/
theorem even_quartic_nonsquare (b c : ℚ)
    (hmid : Irreducible (X^2 + C b * X + C c))
    (hn : Irreducible (X^2 + C (-c))) : Irreducible (X^4 + C b * X^2 + C c) := by
  apply even_quartic_sound b c hmid
  intro s eq
  exfalso
  apply quadratic_no_root (b := 0) (c := -c) (x := s) (by simpa using hn)
  linear_combination eq

private def translate (r : ℚ) : ℚ[X] ≃+* ℚ[X] where
  toFun p := p.comp (X + C r)
  invFun p := p.comp (X + C (-r))
  left_inv p := by
    change (p.comp (X + C r)).comp (X + C (-r)) = p
    rw [comp_assoc]; simp [add_comp,add_assoc]
  right_inv p := by
    change (p.comp (X + C (-r))).comp (X + C r) = p
    rw [comp_assoc]; simp [add_comp,add_assoc]
  map_mul' p q := mul_comp _ _ _
  map_add' p q := add_comp

/-- The adapter's integer shift is checked with exact coefficient
identities, which suffice to transport the same irreducibility proof. -/
theorem shifted_even_quartic_sound (a b c d r : ℚ)
    (cubic : d + 4*r = 0) (linear : a + 2*b*r - 8*r^3 = 0)
    (proof : Irreducible (X^4 + C (b-6*r^2) * X^2 + C (c+a*r+b*r^2-3*r^4))) :
    Irreducible (X^4+C d*X^3+C b*X^2+C a*X+C c) := by
  apply (MulEquiv.irreducible_iff (translate r).toMulEquiv).mp
  change Irreducible ((X^4+C d*X^3+C b*X^2+C a*X+C c).comp (X+C r))
  have d_eq : d = -4*r := by linarith
  have a_eq : a = 8*r^3-2*b*r := by linarith
  convert proof using 1
  simp only [add_comp,mul_comp,X_pow_comp,C_comp,X_comp]
  rw [d_eq,a_eq]
  simp only [map_sub,map_add,map_mul,map_neg,map_pow,map_ofNat]
  ring

open Aeneas Std Result Cedar.Verified.Returned

/-- Returning from the extracted shift proves all four exact coefficient
identities, including the disappearance of the two odd powers. -/
theorem quartic_shift_values {a b c d r B C' : I64}
    (h : cedar_checking.core.irreducible.quartic_shift a b c d r = ok (some (B,C'))) :
    d.val = -4*r.val ∧ a.val + 2*b.val*r.val = 8*r.val^3 ∧
    B.val = b.val-6*r.val^2 ∧ C'.val = c.val+a.val*r.val+b.val*r.val^2-3*r.val^4 := by
  unfold cedar_checking.core.irreducible.quartic_shift at h
  by_cases aL : a < (-1000000000)#i64
  · rw [ite_eq_left aL] at h; simp only [ok.injEq,reduceCtorEq] at h
  rw [ite_eq_right aL] at h
  by_cases aH : a > 1000000000#i64
  · rw [ite_eq_left aH] at h; simp only [ok.injEq,reduceCtorEq] at h
  rw [ite_eq_right aH] at h
  by_cases bL : b < (-1000000000)#i64
  · rw [ite_eq_left bL] at h; simp only [ok.injEq,reduceCtorEq] at h
  rw [ite_eq_right bL] at h
  by_cases bH : b > 1000000000#i64
  · rw [ite_eq_left bH] at h; simp only [ok.injEq,reduceCtorEq] at h
  rw [ite_eq_right bH] at h
  by_cases cL : c < (-1000000000)#i64
  · rw [ite_eq_left cL] at h; simp only [ok.injEq,reduceCtorEq] at h
  rw [ite_eq_right cL] at h
  by_cases cH : c > 1000000000#i64
  · rw [ite_eq_left cH] at h; simp only [ok.injEq,reduceCtorEq] at h
  rw [ite_eq_right cH] at h
  by_cases rL : r < (-1000)#i64
  · rw [ite_eq_left rL] at h; simp only [ok.injEq,reduceCtorEq] at h
  rw [ite_eq_right rL] at h
  by_cases rH : r > 1000#i64
  · rw [ite_eq_left rH] at h; simp only [ok.injEq,reduceCtorEq] at h
  rw [ite_eq_right rH] at h
  obtain ⟨neg,en,h⟩ := splitBind h
  have dn : d = neg := by
    by_contra ne
    rw [ite_eq_left (show (d != neg) = true by simp [ne])] at h
    simp only [ok.injEq,reduceCtorEq] at h
  subst neg
  simp only [bne_self_eq_false,Bool.false_eq_true,ite_false] at h
  obtain ⟨rr,err,h⟩ := splitBind h
  obtain ⟨bb,ebb,h⟩ := splitBind h
  obtain ⟨br,ebr,h⟩ := splitBind h
  obtain ⟨ll,ell,h⟩ := splitBind h
  obtain ⟨rr',err',h⟩ := splitBind h
  obtain ⟨tt,ett,h⟩ := splitBind h
  have lin : ll = tt := by
    by_contra ne
    rw [ite_eq_left (show (ll != tt) = true by simp [ne])] at h
    simp only [ok.injEq,reduceCtorEq] at h
  simp only [lin,bne_self_eq_false,Bool.false_eq_true,ite_false] at h
  obtain ⟨r6,er6,h⟩ := splitBind h
  obtain ⟨u,eu,h⟩ := splitBind h
  obtain ⟨ar,ear,h⟩ := splitBind h
  obtain ⟨ca,eca,h⟩ := splitBind h
  obtain ⟨br2,ebr2,h⟩ := splitBind h
  obtain ⟨tot,etot,h⟩ := splitBind h
  obtain ⟨r3,er3,h⟩ := splitBind h
  obtain ⟨r4,er4,h⟩ := splitBind h
  obtain ⟨v,ev,h⟩ := splitBind h
  simp only [ok.injEq,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  refine ⟨mul_i64 en, ?_, ?_, ?_⟩
  · have e := congrArg (fun x : I64 => x.val) lin
    rw [add_i64 ell,mul_i64 ebr,mul_i64 ebb,mul_i64 ett,mul_i64 err',mul_i64 err] at e
    change a.val + 2*b.val*r.val = 8*(r.val*r.val)*r.val at e
    rw [e]; ring
  · rw [sub_i64 eu,mul_i64 er6,mul_i64 err]
    change b.val-6*(r.val*r.val) = _
    ring
  · rw [sub_i64 ev,add_i64 etot,add_i64 eca,mul_i64 ear,mul_i64 ebr2,mul_i64 er4,mul_i64 er3,mul_i64 err]
    change c.val+a.val*r.val+b.val*(r.val*r.val)-3*(r.val*r.val)*(r.val*r.val) = _
    ring

/-- The extracted coefficient replay transports the even quartic proof to
exactly the polynomial presented by the caller. -/
theorem quartic_shift_sound {a b c d r B C' : I64}
    (h : cedar_checking.core.irreducible.quartic_shift a b c d r = ok (some (B,C')))
    (even : Irreducible (X^4+C (B.val : ℚ)*X^2+C (C'.val : ℚ))) :
    Irreducible (X^4+C (d.val : ℚ)*X^3+C (b.val : ℚ)*X^2+C (a.val : ℚ)*X+C (c.val : ℚ)) := by
  obtain ⟨hd,ha,hb,hc⟩ := quartic_shift_values h
  apply shifted_even_quartic_sound _ _ _ _ (r.val : ℚ)
  · have e : (d.val : ℚ) = -4*(r.val : ℚ) := by exact_mod_cast hd
    rw [e]; ring
  · have e : (a.val : ℚ) + 2*(b.val : ℚ)*(r.val : ℚ) = 8*(r.val : ℚ)^3 := by exact_mod_cast ha
    rw [e,sub_self]
  · have eB : (B.val : ℚ) = b.val-6*(r.val : ℚ)^2 := by exact_mod_cast hb
    have eC : (C'.val : ℚ) = (c.val : ℚ)+a.val*(r.val : ℚ)+b.val*(r.val : ℚ)^2-3*(r.val : ℚ)^4 := by exact_mod_cast hc
    rwa [← eB,← eC]


/-- Replaying a square-root hint yields the matching-constant cases with
both signs of that root. -/
theorem quartic_square_sides_values {b c s lo hi : I64}
    (h : cedar_checking.core.irreducible.quartic_square_sides b c s = ok (some (lo,hi))) :
    s.val*s.val = c.val ∧ lo.val = b.val-2*s.val ∧ hi.val = b.val+2*s.val := by
  unfold cedar_checking.core.irreducible.quartic_square_sides at h
  iterate 4 (split at h; · simp at h)
  obtain ⟨ss,hss,h⟩ := splitBind h
  have root : ss = c := by by_contra ne; simp [ne] at h
  simp only [root,bne_self_eq_false,Bool.false_eq_true,ite_false] at h
  obtain ⟨s2,hs2,h⟩ := splitBind h
  obtain ⟨l,hl,h⟩ := splitBind h
  obtain ⟨u,hu,h⟩ := splitBind h
  simp only [ok.injEq,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  refine ⟨?_,?_,?_⟩
  · rw [← mul_i64 hss,root]
  · rw [sub_i64 hl,mul_i64 hs2]; rfl
  · rw [add_i64 hu,mul_i64 hs2]; rfl

/-- The three extracted quadratic verdicts, together with the checked
square-root hint, prove an even quartic irreducible over ℚ. -/
theorem quartic_square_sides_sound {b c s lo hi k l h' : I64}
    (sides : cedar_checking.core.irreducible.quartic_square_sides b c s = ok (some (lo,hi)))
    (mid : cedar_checking.core.irreducible.quadratic 1#i64 b c k = ok true)
    (low : cedar_checking.core.irreducible.quadratic 1#i64 0#i64 lo l = ok true)
    (high : cedar_checking.core.irreducible.quadratic 1#i64 0#i64 hi h' = ok true) :
    Irreducible (X^4+C (b.val : ℚ)*X^2+C (c.val : ℚ)) := by
  obtain ⟨sc,sl,sh⟩ := quartic_square_sides_values sides
  have eq : (s.val : ℚ)*(s.val : ℚ) = (c.val : ℚ) := by exact_mod_cast sc
  have el : (lo.val : ℚ) = (b.val : ℚ)-2*(s.val : ℚ) := by exact_mod_cast sl
  have eh : (hi.val : ℚ) = (b.val : ℚ)+2*(s.val : ℚ) := by exact_mod_cast sh
  rw [← eq]
  apply even_quartic_square
  · rw [eq]; simpa using quadratic_sound mid
  · rw [← el]; simpa using quadratic_sound low
  · rw [← eh]; simpa using quadratic_sound high

/-- A nonsquare constant instead needs just one additional extracted
quadratic verdict. -/
theorem quartic_nonsquare_sound {b c nc k l : I64}
    (neg : nc.val = -c.val)
    (mid : cedar_checking.core.irreducible.quadratic 1#i64 b c k = ok true)
    (side : cedar_checking.core.irreducible.quadratic 1#i64 0#i64 nc l = ok true) :
    Irreducible (X^4+C (b.val : ℚ)*X^2+C (c.val : ℚ)) := by
  apply even_quartic_nonsquare
  · simpa using quadratic_sound mid
  · rw [← (show (nc.val : ℚ) = -(c.val : ℚ) by exact_mod_cast neg)]
    simpa using quadratic_sound side

/-- The reciprocal case in which the repeated constants can only be ±1. -/
theorem biquadratic_sound (b : ℚ)
    (hmid : Irreducible (X^2 + C b * X + 1))
    (hpos : Irreducible (X^2 + C (b - 2)))
    (hneg : Irreducible (X^2 + C (b + 2))) : Irreducible (X^4 + C b * X^2 + 1) := by
  simpa using even_quartic_square b 1 (by simpa using hmid)
    (by simpa using hpos) (by simpa using hneg)

end Cedar.Verified.Checking.Structure
