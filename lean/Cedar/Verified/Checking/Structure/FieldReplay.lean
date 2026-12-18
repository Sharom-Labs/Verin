module
public import Cedar.Verified.Checking.Structure.FrobeniusReplay
public import Cedar.Verified.Checking.Structure.Modular
public import Cedar.Verified.Poly.Degree
import all Cedar.Extracted.Checking.Gaussian

@[expose] public noncomputable section
namespace Cedar.Verified.Checking.Structure
open Aeneas Std Result WP Polynomial Cedar.Verified.Poly Cedar.Verified.Returned
open cedar_checking.core.irreducible

/-- Inputs to the arithmetic kernels are canonical, and their dense
products fit in scalar-indexed storage. -/
structure ModularProductRoom (a b : MP) : Prop where
  left : a.coefficients.val.length + 65536 ≤ Usize.max
  total : a.coefficients.val.length + b.coefficients.val.length ≤ Usize.max

open cedar_checking.core.irreducible.frobenius in
/-- Isolate the contract of the modular adapter in terms of replayed Rust
calls. The witnesses need not come from any particular producer. -/
def modular_frobenius_spec {S : Type} {ops : Frobenius S MP ErrorP} {a : S}
    {m : M} (pos : 0 < modulus m) {f : MP} (hf : mRep m (mVal m f) f)
    {run : Exec} (readyRun : ready (some run))
    (products : ∀ l r t : MP, mRep m (mVal m l) l → mRep m (mVal m r) r →
      ops.product a l r = ok (.Ok (some t)) →
      ∃ q, mRep m (mVal m q) q ∧ mRep m (mVal m t) t ∧
        ModularProductRoom l r ∧ ModularProductRoom f q ∧
        modular_reduction l r f q t run = ok (.Ok true))
    (units : ∀ r x : MP, mRep m (mVal m r) r → mRep m (mVal m x) x →
      ops.coprime_difference a r x = ok (.Ok true) →
      ∃ d s t, mRep m (mVal m s) s ∧ mRep m (mVal m t) t ∧
        ModularProductRoom f s ∧ ModularProductRoom d t ∧
        cedar_polynomials.univariate.modular.arithmetic.ModularPolynomial.subtract r x = ok (.Ok d) ∧
        modular_bezout f d s t run = ok (.Ok true)) :
    FrobeniusSpec ops a (mVal m f) where
  valid v := mRep m (mVal m v) v
  value := mVal m
  product_ok := by
    intro l r t hl hr h
    obtain ⟨q,hq,ht,sr,sf,verified⟩ := products l r t hl hr h
    exact ⟨ht,modular_reduction_sound pos hl hr hf hq ht sr.left sf.left sr.total sf.total
      run readyRun verified⟩
  difference_ok := by
    intro r x hr hx h
    obtain ⟨d,s,t,hs,ht,sf,sd,diff,verified⟩ := units r x hr hx h
    exact modular_frobenius_test_sound pos hf hr hx hs ht (by simp) diff sf.left sd.left sf.total sd.total
      run readyRun verified

open field frobenius

abbrev fieldOps {H : Type} (hints : FieldHints H) :=
  FieldTest.Insts.Cedar_checkingCoreIrreducibleFrobeniusFrobeniusModularPolynomialPolynomialError hints

/-- Preconditions on successful hint outputs are exclusively canonical
storage and kernel capacity; none states division or Bézout correctness. -/
structure FieldRoom {H : Type} (ops : FieldHints H) (hints : H) (m : M) (f : MP) (run : Exec) : Prop where
  reduction : ∀ l r q t : MP, mRep m (mVal m l) l → mRep m (mVal m r) r →
    ops.reduction hints l r f run = ok (.Ok (q,t)) →
    mRep m (mVal m q) q ∧ mRep m (mVal m t) t ∧ ModularProductRoom l r ∧ ModularProductRoom f q
  cofactors : ∀ d s t : MP, mRep m (mVal m d) d → ops.cofactors hints f d run = ok (.Ok (s,t)) →
    mRep m (mVal m s) s ∧ mRep m (mVal m t) t ∧ ModularProductRoom f s ∧ ModularProductRoom d t

/-- Specialize the abstract Frobenius invariant to the extracted modular
adapter, checking the actual equations rather than the hint algorithms. -/
def field_spec {H : Type} (ops : FieldHints H) (hints : H) {m : M} (pos : 0 < modulus m)
    {f : MP} (hf : mRep m (mVal m f) f) {run : Exec} (readyRun : ready (some run))
    (room : FieldRoom ops hints m f run) :
    FrobeniusSpec (fieldOps ops) ⟨f,hints,run⟩ (mVal m f) := by
  apply modular_frobenius_spec pos hf readyRun
  · intro l r t hl hr checked
    unfold fieldOps at checked
    change FieldTest.Insts.Cedar_checkingCoreIrreducibleFrobeniusFrobeniusModularPolynomialPolynomialError.product
      ops ⟨f,hints,run⟩ l r = _ at checked
    simp only [FieldTest.Insts.Cedar_checkingCoreIrreducibleFrobeniusFrobeniusModularPolynomialPolynomialError.product,
      core.result.Result.Insts.CoreOpsTry.branch] at checked
    obtain ⟨⟨q,u⟩,hq,checked⟩ := Checking.passed checked (by simp
      [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
    simp only [bind_ok] at checked
    obtain ⟨b,hb,checked⟩ := Checking.passed checked (by simp
      [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
    cases b with
    | false => simp at checked
    | true =>
      have same : u = t := by simpa using checked
      subst u
      obtain ⟨fq,ft,sl,sf⟩ := room.reduction l r q t hl hr hq
      exact ⟨q,fq,ft,sl,sf,hb⟩
  · intro r x hr hx checked
    change FieldTest.Insts.Cedar_checkingCoreIrreducibleFrobeniusFrobeniusModularPolynomialPolynomialError.coprime_difference
      ops ⟨f,hints,run⟩ r x = _ at checked
    simp only [FieldTest.Insts.Cedar_checkingCoreIrreducibleFrobeniusFrobeniusModularPolynomialPolynomialError.coprime_difference,
      core.result.Result.Insts.CoreOpsTry.branch] at checked
    obtain ⟨d,hd,checked⟩ := Checking.passed checked (by simp
      [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
    simp only [bind_ok] at checked
    obtain ⟨⟨a,b⟩,hab,checked⟩ := Checking.passed checked (by simp
      [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
    obtain ⟨_,eq,hrep⟩ := post (mSubtract r x m pos hr.1 hx.1 hr.2.1 hx.2.1) hd
    cases eq
    have drep : mRep m (mVal m d) d := ⟨hrep.1,hrep.2.1,hrep.2.2.1,rfl⟩
    obtain ⟨fa,fb,sf,sd⟩ := room.cofactors d a b drep hab
    exact ⟨d,a,b,fa,fb,sf,sd,hd,by simpa [bind_ok] using checked⟩

/-- A separability verdict from the concrete extracted adapter. -/
theorem field_separable_sound {H : Type} (ops : FieldHints H) (hints : H) {m : M}
    (pos : 0 < modulus m) {f : MP} (hf : mRep m (mVal m f) f)
    {run : Exec} (readyRun : ready (some run)) (room : FieldRoom ops hints m f run)
    (checked : separable ops f hints run = ok (.Ok true)) : (mVal m f).Separable := by
  simp only [separable,core.result.Result.Insts.CoreOpsTry.branch] at checked
  obtain ⟨d,hd,checked⟩ := splitBind checked
  obtain ⟨⟨a,b⟩,hab,checked⟩ := Checking.passed checked (by simp
    [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  have hrep := post (mDerivative f m pos hf.1) hd
  have drep : mRep m (mVal m d) d := ⟨hrep.1,hrep.2.1,hrep.2.2.1,rfl⟩
  obtain ⟨fa,fb,sf,sd⟩ := room.cofactors d a b drep hab
  exact modular_separable_sound pos hf fa fb hd sf.left sd.left sf.total sd.total run readyRun (by simpa [bind_ok] using checked)

open cedar_polynomials.univariate.modular cedar_polynomials.cedar_number_theory.modular in
private theorem clone_modular (x : MP) :
    ModularPolynomial.Insts.CoreCloneClone.clone x = ok x := by
  unfold ModularPolynomial.Insts.CoreCloneClone.clone Modulus.Insts.CoreCloneClone.clone
  have hv := copyVec core.clone.CloneU64 (by intro x; rfl) x.coefficients
  cases h : alloc.vec.CloneVec.clone core.clone.CloneU64 x.coefficients <;>
    simp only [h,WP.spec_ok,WP.spec_vis,WP.spec_div] at hv
  simp [hv]

/-- A Frobenius verdict from the concrete extracted adapter. -/
theorem field_accepts_sound {H : Type} (ops : FieldHints H) (hints : H) {m : M}
    [Fact (modulus m).Prime] {f one x : MP}
    (hf : mRep m (mVal m f) f) (ho : mRep m 1 one) (hx : mRep m X x)
    {run : Exec} (readyRun : ready (some run)) (room : FieldRoom ops hints m f run)
    {p : U64} (eq : p.val = modulus m) {tests : Usize}
    (deg : 0 < (mVal m f).natDegree) (count : tests.val = (mVal m f).natDegree / 2)
    (checked : field.accepts ops f one x p tests hints run = ok (.Ok true)) :
    Irreducible (mVal m f) := by
  have pos : 0 < modulus m := (Fact.out : (modulus m).Prime).pos
  exact frobenius_accepts_sound (field_spec ops hints pos hf readyRun room) _ clone_modular
    ⟨ho.1,ho.2.1,ho.2.2.1,rfl⟩ ho.2.2.2 ⟨hx.1,hx.2.1,hx.2.2.1,rfl⟩ hx.2.2.2
    (by simpa [Nat.card_eq_fintype_card,ZMod.card] using eq) deg count checked

end Cedar.Verified.Checking.Structure
