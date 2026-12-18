module
public import Cedar.Verified.Poly.Residue
public import Cedar.Verified.Checking.Arithmetic
public import Cedar.Verified.Poly.PowerIndex
public import Cedar.Verified.Capacity
import all Cedar.Extracted.Checking.Gaussian

@[expose] public noncomputable section
namespace Cedar.Verified.Checking.Structure
open Aeneas Std Result WP Polynomial Cedar.Verified.Poly
open Cedar.Verified.Returned cedar_arithmetic integer
open cedar_checking.core.irreducible.image

private theorem passedFlow {A B E : Type} {x : Result (core.result.Result A E)}
    {k : core.result.Result A E → Result B} {b : B} (h : Std.bind x k = ok b)
    (bad : ∀ e, k (.Err e) ≠ ok b) : ∃ a, x = ok (.Ok a) ∧ k (.Ok a) = ok b := by
  obtain ⟨r,hr,checked⟩ := splitBind h
  cases r with
  | Err e => exact (bad e checked).elim
  | Ok a => exact ⟨a,hr,checked⟩

def residueWord (output : List U64) (i : ℕ) : U64 := output.getD i 0#u64

private theorem residueWord_coeff {m : M} (output : List U64) (i : ℕ) :
    (dense (residue m) output).coeff i = (residueWord output i).val := by
  rw [dense_coeff]
  by_cases inRange : i < output.length
  · simp [atD,inRange,residue,residueWord,List.getD_eq_getElem?_getD]
  · simp [atD,inRange,residueWord,List.getD_eq_getElem?_getD]

theorem coefficient_images {m : M} (input : List Z) (output : List U64)
    (len : output.length ≤ input.length)
    (agreement : ∀ (j : ℕ) (hj : j < input.length),
      ((value input[j] : ℤ) : ZMod (modulus m)) = (residueWord output j).val) :
    dense (residue m) output = (dense value input).map (Int.castRingHom (ZMod (modulus m))) := by
  ext i
  rw [residueWord_coeff,coeff_map]
  by_cases hi : i < input.length
  · rw [inside _ _ _ hi]
    exact (agreement i hi).symm
  · have ilen : output.length ≤ i := by omega
    rw [outside _ _ _ (by omega : input.length ≤ i)]
    simp [residueWord,List.getD_eq_getElem?_getD,List.getElem?_eq_none ilen]

/-- The proposed prime-field image is canonical when representatives are
in range and a stored last coefficient (if any) is nonzero. -/
theorem canonical_image {m : M} {img : MP}
    (same : img.modulus = m) (fits : Fits (reduced m) img.coefficients.val)
    (nonzero : ∀ h : 0 < img.coefficients.val.length,
      img.coefficients.val[img.coefficients.val.length - 1] ≠ 0#u64) :
    mRep m (mVal m img) img := by
  refine ⟨same,fits,?_,rfl⟩
  intro pos
  exact fun zero => nonzero pos ((residue_zero m _ (fits _ (by omega))).mp zero)

private theorem readResidue (xs : Aeneas.Std.Slice U64) (i : Usize) :
    (if i < xs.len then xs.index_usize i else ok 0#u64) = ok (residueWord xs.val i.val) := by
  by_cases h : i.val < xs.val.length
  · have h' : i < xs.len := by scalar_tac
    simp only [h',ite_true,Aeneas.Std.Slice.index_usize,Aeneas.Std.Slice.getElem?_Usize_eq,
      residueWord,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
  · have h' : ¬ i < xs.len := by scalar_tac
    simp [h',residueWord,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : xs.val.length ≤ i.val)]

private theorem matches_loop_sound (characteristic : U64) (positive : 0 < characteristic.val)
    (run : Exec) (hr : ready (some run)) (xs : Aeneas.Std.Slice Z) (ys : Aeneas.Std.Slice U64)
    (fit : Fits (fun x => valid x ∧ limbs x < Usize.max) xs.val)
    {field : Z} (validField : valid field) (room : limbs field < Usize.max)
    (fv : value field = (characteristic.val : ℤ)) (i : Usize) (flag : Bool)
    (checked : matches_loop0 characteristic run xs ys field i flag = ok (.Ok true)) :
    flag = true ∧ ∀ (j : ℕ) (hj : j < xs.val.length), i.val ≤ j →
      (residueWord ys.val j).val < characteristic.val ∧
      (value xs.val[j] : ZMod characteristic.val) = (residueWord ys.val j).val := by
  have pos : 0 < value field := by rw [fv]; exact_mod_cast positive
  unfold matches_loop0 at checked
  apply loopOk (fun s => matches_loop0.body characteristic run xs ys field s.1 s.2)
    (fun s r => r = .Ok true → s.2 = true ∧ ∀ (j : ℕ) (hj : j < xs.val.length), s.1.val ≤ j →
      (residueWord ys.val j).val < characteristic.val ∧
      (value xs.val[j] : ZMod characteristic.val) = (residueWord ys.val j).val)
    _ _ (i,flag) (.Ok true) checked rfl
  · rintro ⟨n,b⟩ r step rfl
    unfold matches_loop0.body at step
    cases b
    · simp at step
    simp only [ite_true] at step
    refine ⟨rfl,?_⟩
    intro j hj lower
    have lt : n < xs.len := by scalar_tac
    simp only [lt,ite_true,core.result.Result.Insts.CoreOpsTry.branch] at step
    obtain ⟨a,ha,step⟩ := splitBind step
    obtain ⟨⟨q,rm⟩,hd,step⟩ := passedFlow step (by simp
      [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
    simp only [bind_ok] at step
    obtain ⟨w,_,step⟩ := splitBind step
    obtain ⟨b,_,step⟩ := splitBind step
    obtain ⟨_,_,step⟩ := splitBind step
    simp at step
  · rintro ⟨n,b⟩ ⟨next,flag⟩ r step ih eq
    unfold matches_loop0.body at step
    cases b
    · simp at step
    simp only [ite_true] at step
    by_cases lt : n < xs.len
    · have ni : n.val < xs.val.length := by scalar_tac
      simp only [lt,ite_true,core.result.Result.Insts.CoreOpsTry.branch] at step
      obtain ⟨a,ha,step⟩ := splitBind step
      have ea : a = xs.val[n.val] := by
        unfold Aeneas.Std.Slice.index_usize at ha
        rw [Aeneas.Std.Slice.getElem?_Usize_eq,List.getElem?_eq_getElem ni] at ha
        simpa using ha.symm
      subst a
      obtain ⟨⟨q,rm⟩,hd,step⟩ := passedFlow step (by simp
        [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
      simp only [bind_ok] at step
      rw [readResidue ys n] at step
      simp only [bind_ok] at step
      obtain ⟨matchFlag,hm,step⟩ := splitBind step
      obtain ⟨k,hk,step⟩ := splitBind step
      have e : k = next ∧ matchFlag = flag := by simpa using step
      rcases e with ⟨rfl,rfl⟩
      obtain ⟨rfl,later⟩ := ih eq
      have add := UScalar.add_equiv n 1#usize
      rw [hk] at add
      have nextI : k.val = n.val+1 := add.2.1
      refine ⟨rfl,?_⟩
      intro j hj nj
      by_cases he : n.val = j
      · subst j
        let w := residueWord ys.val n.val
        change (if w < characteristic then _ else _) = _ at hm
        by_cases inside : w < characteristic
        · simp only [inside,ite_true] at hm
          obtain ⟨z,hz,hcmp⟩ := splitBind hm
          have zv := (post (zIndex w) hz).2
          have req := (post (integer_equal rm z) hcmp).mp rfl
          obtain ⟨q',r',ep,_,_,sum,_⟩ := post
            (divide_floor_spec xs.val[n.val] field (fit _ ni).1 validField pos.ne'
              (fit _ ni).2 room run hr) hd
          have pair : q' = q ∧ r' = rm := by simpa using ep.symm
          rcases pair with ⟨rfl,rfl⟩
          refine ⟨by scalar_tac,?_⟩
          rw [req,zv,fv] at sum
          have c := congrArg (fun v : ℤ => (v : ZMod characteristic.val)) sum
          simpa using c.symm
        · simp [inside] at hm
      · change n.val ≤ j at nj
        exact later j hj (show k.val ≤ j by omega)
    · simp [lt] at step

private theorem accepted_image {f : ZP} {img : MP} {p : U64} (same : img.modulus.value = p)
    (positive : 0 < p.val) (run : Exec) (hr : ready (some run))
    (fit : Fits (fun x => valid x ∧ limbs x < Usize.max) f.coefficients.val)
    (len : img.coefficients.val.length ≤ f.coefficients.val.length)
    (top : ∀ h : 0 < img.coefficients.val.length,
      img.coefficients.val[img.coefficients.val.length - 1] ≠ 0#u64)
    (checked : (do
      let field ← Integer.from_u64 p
      matches_loop0 p run f.coefficients.deref img.coefficients.deref field 0#usize true) = ok (.Ok true)) :
    mRep img.modulus ((zVal f).map (Int.castRingHom (ZMod (modulus img.modulus)))) img := by
  obtain ⟨field,hfield,checked⟩ := splitBind checked
  obtain ⟨vf,ef⟩ := post (zIndex p) hfield
  have room : limbs field < Usize.max := by have := vf.2; scalar_tac
  obtain ⟨_,rest⟩ := matches_loop_sound p positive run hr f.coefficients.deref img.coefficients.deref
    (by simpa [alloc.vec.Vec.deref] using fit) vf.1 room ef 0#usize true checked
  simp only [alloc.vec.Vec.deref] at rest
  have charEq : modulus img.modulus = p.val := by simp [modulus,same]
  have bounded : Fits (reduced img.modulus) img.coefficients.val := by
    intro i hi
    have check := (rest i (by simpa [alloc.vec.Vec.deref] using (show i < f.coefficients.val.length by omega))
      (by scalar_tac)).1
    simpa [reduced,charEq,alloc.vec.Vec.deref,residueWord,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi] using check
  refine ⟨rfl,bounded,(canonical_image rfl bounded top).2.2.1,?_⟩
  apply coefficient_images _ _ len
  intro i hi
  rw [charEq]
  simpa only [Slice.from_val] using (rest i (by simpa using hi) (by scalar_tac)).2

open cedar_polynomials.univariate.modular cedar_polynomials.univariate.integer
  cedar_polynomials.cedar_number_theory.modular in
/-- Successful coefficient-by-coefficient replay proves that the proposed
field polynomial is exactly the integer input reduced modulo `p`. -/
theorem image_matches_sound (f : ZP) (img : MP) (p : U64) (run : Exec) (hr : ready (some run))
    (fit : Fits (fun x => valid x ∧ limbs x < Usize.max) f.coefficients.val)
    (checked : cedar_checking.core.irreducible.image.«matches» f img p run = ok (.Ok true)) :
    img.modulus.value = p ∧ 1 < p.val ∧
    mRep img.modulus ((zVal f).map (Int.castRingHom (ZMod (modulus img.modulus)))) img := by
  simp only [cedar_checking.core.irreducible.image.«matches»,cedar_checking.cedar_polynomials.univariate.modular.ModularPolynomial.impl.modulus,Modulus.impl.value,bind_ok] at checked
  by_cases small : p < 2#u64
  · simp [small] at checked
  have primeSize : 1 < p.val := by scalar_tac
  by_cases same : img.modulus.value = p
  · refine ⟨same,primeSize,?_⟩
    simp only [small,same,ite_false,bne_self_eq_false,Bool.false_eq_true,
      IntegerPolynomial.impl.coefficients,cedar_checking.cedar_polynomials.univariate.modular.ModularPolynomial.impl.coefficients,bind_ok] at checked
    by_cases large : img.coefficients.deref.len > f.coefficients.deref.len
    · simp [large] at checked
    have len : img.coefficients.val.length ≤ f.coefficients.val.length := by
      have v : ¬ f.coefficients.deref.len.val < img.coefficients.deref.len.val := large
      simpa [Slice.len_val,Slice.length,alloc.vec.Vec.deref] using Nat.le_of_not_gt v
    simp only [large,ite_false] at checked
    by_cases empty : img.coefficients.deref.length = 0
    · have e : core.slice.Slice.is_empty img.coefficients.deref = ok true := by
        simp [core.slice.Slice.is_empty,empty]
      simp only [e,bind_ok,ite_true] at checked
      exact accepted_image same (by omega) run hr fit len (by
        intro h
        have z : img.coefficients.val.length = 0 := by simpa [Slice.length,alloc.vec.Vec.deref] using empty
        omega) checked
    · have e : core.slice.Slice.is_empty img.coefficients.deref = ok false := by
        simp [core.slice.Slice.is_empty,empty]
      simp only [e,bind_ok,Bool.false_eq_true,ite_false] at checked
      obtain ⟨j,hj,checked⟩ := splitBind checked
      obtain ⟨w,hw,checked⟩ := splitBind checked
      have sub := UScalar.sub_equiv img.coefficients.deref.len 1#usize
      rw [hj] at sub
      have nzlen : 0 < img.coefficients.val.length := Nat.pos_of_ne_zero (by simpa [Slice.length,alloc.vec.Vec.deref] using empty)
      have jval : j.val = img.coefficients.val.length - 1 := by
        have hj' : img.coefficients.val.length = j.val + 1 := by
          simpa [Slice.len_val,Slice.length,alloc.vec.Vec.deref] using sub.2.1
        omega
      have idx : j.val < img.coefficients.deref.val.length := by
        simp [alloc.vec.Vec.deref]; omega
      unfold Aeneas.Std.Slice.index_usize at hw
      rw [Aeneas.Std.Slice.getElem?_Usize_eq,List.getElem?_eq_getElem idx] at hw
      have word : w = img.coefficients.val[img.coefficients.val.length - 1] := by
        simpa [alloc.vec.Vec.deref,jval] using hw.symm
      by_cases zero : w = 0#u64
      · simp [zero] at checked
      · simp only [zero,ite_false] at checked
        exact accepted_image same (by omega) run hr fit len (fun _ neq => zero (word.trans neq)) checked
  · simp [small,same] at checked

/-- The checked reduction cannot hide a degree drop: a canonical image
of the same dense length has a nonzero leading residue. -/
theorem image_leading_ne_zero {m : M} {f : ZP} {fbar : MP} (hf : zValid f)
    (pos : 0 < (zVal f).natDegree) (rep : mRep m (mVal m fbar) fbar)
    (eq : mVal m fbar = (zVal f).map (Int.castRingHom (ZMod (modulus m))))
    (len : fbar.coefficients.val.length = f.coefficients.val.length) :
    ((zVal f).leadingCoeff : ZMod (modulus m)) ≠ 0 := by
  have nonempty : 0 < f.coefficients.val.length := by
    by_contra! h
    have nil : f.coefficients.val = [] := List.length_eq_zero_iff.mp (by omega)
    simp [zVal,nil,dense,part] at pos
  have deg := natDegree_eq_of_degree_eq_some (dense_degree hf.2 nonempty)
  have degree : (zVal f).natDegree = f.coefficients.val.length-1 := deg
  intro zero
  have last : 0 < fbar.coefficients.val.length := by omega
  have e := congrArg (fun g : (ZMod (modulus m))[X] => g.coeff (fbar.coefficients.val.length-1)) eq
  have content := rep.2.2.1 last
  apply content
  change residue m fbar.coefficients.val[fbar.coefficients.val.length - 1] = 0
  have c := inside (residue m) fbar.coefficients.val (fbar.coefficients.val.length-1) (by omega)
  have ce : (mVal m fbar).coeff (fbar.coefficients.val.length-1) =
      residue m fbar.coefficients.val[fbar.coefficients.val.length - 1] := c
  rw [← ce,e,coeff_map,len,← degree]
  exact zero

end Cedar.Verified.Checking.Structure
