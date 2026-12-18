module
public import Cedar.Verified.Checking.Structure.CapacityReplay
public import Cedar.Verified.Checking.Structure.Center
public import Cedar.Verified.Poly.Construct
public import Cedar.Verified.Checking.Structure.PseudoReject
public import Cedar.Verified.Checking.Arithmetic
import all Cedar.Extracted.Checking.Gaussian

@[expose] public noncomputable section
namespace Cedar.Verified.Checking.Structure
open Aeneas Std Result WP Polynomial Cedar.Verified.Returned Cedar.Verified.Poly cedar_arithmetic integer

def CenteredVector (m : ℕ) (input output : List Z) : Prop :=
  output.length = input.length ∧ Fits valid output ∧
    ∀ (i : ℕ) (hi : i < output.length),
      -(m : ℤ) < 2 * value output[i] ∧ 2 * value output[i] ≤ m ∧
        (m : ℤ) ∣ atD value input i - value output[i]

/-- Trimming the output of the coefficient loop preserves both the
centered interval and the congruence, including trailing zeros. -/
theorem centered_dense {m : ℕ} (pos : 0 < m) {input output : List Z}
    (h : CenteredVector m input output) :
    (∀ i, -(m : ℤ) < 2*(dense value output).coeff i ∧ 2*(dense value output).coeff i ≤ m) ∧
    (dense value output).map (Int.castRingHom (ZMod m)) =
      (dense value input).map (Int.castRingHom (ZMod m)) := by
  have positive : (0 : ℤ) < m := by exact_mod_cast pos
  constructor
  · intro i
    by_cases hi : i < output.length
    · rw [inside _ _ _ hi]
      exact ⟨(h.2.2 i hi).1,(h.2.2 i hi).2.1⟩
    · rw [outside _ _ _ (by omega)]
      omega
  · ext i
    simp only [coeff_map,dense_coeff]
    by_cases hi : i < output.length
    · simp only [atD, dite_eq_left hi]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mpr (h.2.2 i hi).2.2
    · have hin : ¬ i < input.length := by rw [← h.1]; exact hi
      simp [atD,hi,hin]

private theorem centeredVector_push {m : ℕ} {input output : List Z} {r : Z}
    (h : CenteredVector m (input.take output.length) output) (hi : output.length < input.length)
    (vr : valid r) (l : -(m : ℤ) < 2 * value r) (u : 2 * value r ≤ m)
    (eq : (m : ℤ) ∣ value input[output.length] - value r) :
    CenteredVector m (input.take (output.length+1)) (output ++ [r]) := by
  refine ⟨by simp [Nat.min_eq_left (by omega : output.length+1 ≤ input.length)],h.2.1.append vr, ?_⟩
  intro i idx
  by_cases before : i < output.length
  · rw [List.getElem_append_left before]
    have old := h.2.2 i before
    have short : i < (input.take output.length).length := by rw [← h.1]; exact before
    have long : i < (input.take (output.length+1)).length := by simp; omega
    simpa only [atD,dite_eq_left short,dite_eq_left long,List.getElem_take] using old
  · have here : i = output.length := by simp at idx; omega
    subst i
    have last : output.length < (input.take (output.length+1)).length := by simp; omega
    simp only [List.getElem_append_right (i := output.length) le_rfl, Nat.sub_self,
      List.getElem_cons_zero, atD, dite_eq_left last, List.getElem_take]
    exact ⟨l,u,eq⟩

open cedar_checking.core.irreducible.lifted

private theorem centered_loop_sound {m : ℕ} {modu : Z} (hv : valid modu)
    (size : limbs modu < Usize.max) (mv : value modu = (m : ℤ)) (pos : 0 < m)
    (run : Exec) (readyRun : ready (some run)) (input : Aeneas.Std.Slice Z)
    (fi : Fits (fun x => valid x ∧ limbs x < Usize.max) input.val)
    {out : ZP} (accepted : centered_loop modu run input (alloc.vec.Vec.new Z) 0#usize = ok (.Ok out)) :
    ∃ xs, CenteredVector m input.val xs ∧ Cedar.Verified.Poly.zRep (dense value xs) out := by
  have mpos : 0 < value modu := by rw [mv]; exact_mod_cast pos
  unfold centered_loop at accepted
  let Inv := fun (s : Vec Z × Usize) =>
    s.1.val.length = s.2.val ∧ s.2.val ≤ input.val.length ∧
      CenteredVector m (input.val.take s.2.val) s.1.val
  have done (s : Vec Z × Usize) (r : core.result.Result ZP cedar_arithmetic.error.ArithmeticError)
      (ret : centered_loop.body modu run input s.1 s.2 = ok (.done r)) (okRet : r = .Ok out)
      (inv : Inv s) : ∃ xs, CenteredVector m input.val xs ∧ Cedar.Verified.Poly.zRep (dense value xs) out := by
    rcases s with ⟨v,i⟩
    subst r
    unfold centered_loop.body at ret
    by_cases live : i < input.len
    · simp only [live,ite_true,core.result.Result.Insts.CoreOpsTry.branch] at ret
      obtain ⟨x,hx,ret⟩ := splitBind ret
      obtain ⟨res,hres,ret⟩ := splitBind ret
      cases res with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at ret
      | Ok c =>
        simp only [bind_ok] at ret
        obtain ⟨w,_,ret⟩ := splitBind ret
        obtain ⟨j,_,ret⟩ := splitBind ret
        simp at ret
    · obtain ⟨hidx,hend,h⟩ := inv
      change i.val ≤ input.val.length at hend
      have eq : i.val = input.val.length := by
        have ge : input.val.length ≤ i.val := by scalar_tac
        omega
      simp only [live,ite_false] at ret
      obtain ⟨x,hx,ret⟩ := splitBind ret
      have ex : x = out := by simpa using ret
      subst x
      exact ⟨v.val,by simpa [eq] using h,post (zNew v h.2.1) hx⟩
  have cont (s t : Vec Z × Usize) (r : core.result.Result ZP cedar_arithmetic.error.ArithmeticError)
      (ret : centered_loop.body modu run input s.1 s.2 = ok (.cont t)) (inv : Inv s) : Inv t := by
    rcases s with ⟨v,i⟩
    obtain ⟨hidx,hend,h⟩ := inv
    unfold centered_loop.body at ret
    by_cases live : i < input.len
    · have hi : i.val < input.val.length := by scalar_tac
      simp only [live,ite_true,core.result.Result.Insts.CoreOpsTry.branch] at ret
      obtain ⟨x,hx,ret⟩ := splitBind ret
      have hget : x = input.val[i.val] := by
        unfold Aeneas.Std.Slice.index_usize at hx
        rw [Aeneas.Std.Slice.getElem?_Usize_eq,List.getElem?_eq_getElem hi] at hx
        simpa using hx.symm
      subst x
      obtain ⟨res,hres,ret⟩ := splitBind ret
      obtain ⟨c,eqc,hc,⟨lo,up⟩,residue⟩ := post (centered_coefficient_sound _ modu
        (fi _ hi).1 hv (fi _ hi).2 size mpos run readyRun) hres
      subst res
      simp only [bind_ok] at ret
      obtain ⟨w,hw,ret⟩ := splitBind ret
      obtain ⟨j,hj,ret⟩ := splitBind ret
      have ht : (w,j) = t := by simpa using ret
      subst t
      have room : v.val.length < Usize.max := by rw [hidx]; scalar_tac
      have push := post (alloc.vec.Vec.push_spec v c room) hw
      have add := UScalar.add_equiv i 1#usize
      rw [hj] at add
      have next : j.val = i.val+1 := add.2.1
      rw [mv] at lo up residue
      change w.val.length = j.val ∧ j.val ≤ input.val.length ∧
        CenteredVector m (input.val.take j.val) w.val
      rw [push,next]
      refine ⟨by simp [hidx],by omega,?_⟩
      rw [← hidx]
      exact centeredVector_push (hidx.symm ▸ h) (hidx.symm ▸ hi) hc lo up (by simpa only [hidx] using residue)
    · simp only [live,ite_false] at ret
      obtain ⟨x,_,ret⟩ := splitBind ret
      simp at ret
  refine loopOk (fun s => centered_loop.body modu run input s.1 s.2)
    (fun s r => r = .Ok out → Inv s → ∃ xs, CenteredVector m input.val xs ∧
      Cedar.Verified.Poly.zRep (dense value xs) out)
    done (fun s t r ret ih eq inv => ih eq (cont s t r ret inv))
    (alloc.vec.Vec.new Z,0#usize) (.Ok out) accepted rfl ?_
  simp [Inv,CenteredVector,alloc.vec.Vec.new,Fits]

/-- The extracted dense centering loop preserves the polynomial residue and
establishes the canonical interval for every coefficient, not just those
stored in the trimmed result. -/
theorem centered_sound {m : ℕ} {modu : Z} (hv : valid modu)
    (size : limbs modu < Usize.max) (mv : value modu = (m : ℤ)) (pos : 0 < m)
    (run : Exec) (readyRun : ready (some run)) (input out : ZP)
    (fi : Fits (fun x => valid x ∧ limbs x < Usize.max) input.coefficients.val)
    (accepted : centered input modu run = ok (.Ok out)) :
    zValid out ∧
    (∀ i, -(m : ℤ) < 2*(zVal out).coeff i ∧ 2*(zVal out).coeff i ≤ m) ∧
    (zVal out).map (Int.castRingHom (ZMod m)) = (zVal input).map (Int.castRingHom (ZMod m)) := by
  simp only [centered,cedar_polynomials.univariate.integer.IntegerPolynomial.impl.coefficients,
    bind_ok] at accepted
  obtain ⟨xs,h,valid,e⟩ := centered_loop_sound hv size mv pos run readyRun _
    (by simpa [alloc.vec.Vec.deref] using fi) accepted
  have conclusion := centered_dense pos h
  refine ⟨valid,?_⟩
  rw [e]
  simpa [zVal,alloc.vec.Vec.deref] using conclusion

/-- Connect the exact schoolbook product with the centered representative
used both by lifted product replay and by subset extensions. -/
theorem centered_product_sound {m : ℕ} {modu : Z} (vm : valid modu)
    (size : limbs modu < Usize.max) (mv : value modu = (m : ℤ)) (pos : 0 < m)
    (run : Exec) (readyRun : ready (some run)) {l r out : ZP}
    (vl : zValid l) (vr : zValid r)
    (accepted : centered_product l r modu run = ok (.Ok out)) :
    zValid out ∧ (∀ i, -(m : ℤ) < 2*(zVal out).coeff i ∧ 2*(zVal out).coeff i ≤ m) ∧
    (zVal out).map (Int.castRingHom (ZMod m)) = (zVal l * zVal r).map (Int.castRingHom (ZMod m)) := by
  simp only [centered_product,core.result.Result.Insts.CoreOpsTry.branch] at accepted
  obtain ⟨bl,hbl,accepted⟩ := splitBind accepted
  cases bl with
  | false => simp at accepted
  | true => skip
  obtain ⟨br,hbr,accepted⟩ := splitBind accepted
  cases br with
  | false => simp at accepted
  | true => skip
  obtain ⟨ll,fitL⟩ := bounded_sound vl hbl
  obtain ⟨lr,fitR⟩ := bounded_sound vr hbr
  obtain ⟨cap,sz⟩ := fixed_product_room ll lr
  obtain ⟨p,hp,accepted⟩ := Checking.passed accepted (by simp
    [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
     cedar_polynomials.error.PolynomialError.Insts.CoreConvertFromInterrupt.from])
  simp only [bind_ok] at accepted
  obtain ⟨bp,hbp,accepted⟩ := splitBind accepted
  cases bp with
  | false => simp at accepted
  | true => skip
  obtain ⟨c,hc,accepted⟩ := Checking.passed accepted (by
    intro e
    cases e <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      cedar_polynomials.error.PolynomialError.Insts.CoreConvertFromArithmeticError.from])
  have ec : c = out := by simpa using accepted
  subst c
  obtain ⟨_,eq,validP,prod⟩ := post (zSchoolbook l r fitL fitR cap sz run readyRun) hp
  cases eq
  have fitP := (bounded_sound validP hbp).2
  have storage : Fits (fun x => valid x ∧ limbs x < Usize.max) p.coefficients.val := by
    intro i hi
    obtain ⟨hv,capP⟩ := fitP i hi
    have wide := min_usize_max
    exact ⟨hv,by change limbs p.coefficients.val[i] ≤ 129 at capP; omega⟩
  obtain ⟨valid,bound,residue⟩ := centered_sound vm size mv pos run readyRun p out storage hc
  exact ⟨valid,bound,prod ▸ residue⟩

/-- A successful extension keeps the degree budget, centers the exact
product without changing its residue, and proves rational nondivisibility. -/
theorem extend_and_exclude_sound {m : ℕ} {modu : Z} (vm : valid modu) (large : 1 < m)
    (size : limbs modu < Usize.max) (mv : value modu = (m : ℤ))
    (run : Exec) (readyRun : ready (some run)) {f l r out : ZP}
    (vf : zValid f) (vl : zValid l) (vr : zValid r)
    (platform : System.Platform.numBits = 64 ∨ f.coefficients.val.length ≤ 21)
    (left : IsUnit ((zVal l).leadingCoeff : ZMod m)) (right : IsUnit ((zVal r).leadingCoeff : ZMod m))
    (accepted : extend_and_exclude f l r modu run = ok (.Ok (some out))) :
    zValid out ∧ (zVal out).natDegree = (zVal l).natDegree + (zVal r).natDegree ∧
    IsUnit ((zVal out).leadingCoeff : ZMod m) ∧
    (∀ i, -(m : ℤ) < 2*(zVal out).coeff i ∧ 2*(zVal out).coeff i ≤ m) ∧
    (zVal out).map (Int.castRingHom (ZMod m)) = (zVal l * zVal r).map (Int.castRingHom (ZMod m)) ∧
    ¬ (zVal out).map (Int.castRingHom ℚ) ∣ (zVal f).map (Int.castRingHom ℚ) := by
  simp only [extend_and_exclude,core.result.Result.Insts.CoreOpsTry.branch] at accepted
  obtain ⟨p,hp,accepted⟩ := Checking.passed accepted (by simp
    [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  simp only [bind_ok] at accepted
  obtain ⟨bf,hbf,accepted⟩ := splitBind accepted
  cases bf with
  | false => simp at accepted
  | true => skip
  obtain ⟨bc,hbc,accepted⟩ := splitBind accepted
  cases bc with
  | false => simp at accepted
  | true => skip
  obtain ⟨⟨q,remainder⟩,hd,accepted⟩ := Checking.passed accepted (by simp
    [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  simp only [bind_ok, cedar_polynomials.univariate.integer.IntegerPolynomial.is_zero,
    alloc.vec.Vec.is_empty] at accepted
  change (if decide (remainder.coefficients.length = 0) = true then
    ok (core.result.Result.Ok none) else ok (core.result.Result.Ok (some p))) = _ at accepted
  by_cases empty : remainder.coefficients.length = 0
  · simp [empty] at accepted
  · simp only [empty,decide_false,Bool.false_eq_true,ite_false] at accepted
    have equal : p = out := by simpa using accepted
    subst p
    obtain ⟨valid,bound,residue⟩ := centered_product_sound vm size mv (by omega)
      run readyRun vl vr hp
    obtain ⟨lenF,fitF⟩ := bounded_sound vf hbf
    have fit := (bounded_sound valid hbc).2
    have budget := fixed_division_room (b := out.coefficients.val.length) lenF platform
    obtain ⟨degree,unit⟩ := centered_product_degree large left right bound residue
    have nz : zVal out ≠ 0 := by
      let : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
      exact fun h => unit.ne_zero (by simp [h])
    have hrem : remainder.coefficients.val ≠ [] := by simpa using empty
    exact ⟨valid,degree,unit,bound,residue,
      pseudo_divide_excludes f out q remainder fitF fit vf.2 valid.2 budget run readyRun nz hd hrem⟩

end Cedar.Verified.Checking.Structure
