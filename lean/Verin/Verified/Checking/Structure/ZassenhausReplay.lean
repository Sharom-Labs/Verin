module
public import Verin.Verified.Checking.Structure.IntegerImage
public import Verin.Verified.Checking.Structure.FieldReplay
public import Verin.Verified.Checking.Structure.PrimeReplay
public import Verin.Verified.Checking.Structure.LiftModulus
public import Verin.Verified.Checking.Structure.LiftedProductReplay

@[expose] public noncomputable section
namespace Verin.Verified.Checking.Structure
open Aeneas Std Result WP Polynomial Verin.Verified.Poly Verin.Verified.Returned
open verin_arithmetic integer verin_checking.core.irreducible

private theorem reduced_rep {f : ZP} {img : MP} {m : M} {run : Exec}
    (hr : ready (some run)) (fit : Fits (fun x => valid x ∧ limbs x < Usize.max) f.coefficients.val)
    (accepted : image.«matches» f img m.value run = ok (.Ok true)) :
    mRep m ((zVal f).map (Int.castRingHom (ZMod (modulus m)))) img := by
  obtain ⟨same,_,rep⟩ := image_matches_sound f img m.value run hr fit accepted
  have sameM : img.modulus = m := by
    cases m
    cases img with
    | mk modulo v => cases modulo; simp_all
  cases sameM
  exact rep

/-- Interpretation of the actual modular branches used for the separated
input and each monic lift. Only successful returns are evidence. -/
theorem reduced_separable {H : Type} (ops : field.FieldHints H) (hints : H)
    {f : ZP} {img : MP} {m : M} [Fact (modulus m).Prime] {run : Exec}
    (hr : ready (some run)) (fit : Fits (fun x => valid x ∧ limbs x < Usize.max) f.coefficients.val)
    (image : image.«matches» f img m.value run = ok (.Ok true))
    (sep : field.separable ops img hints run = ok (.Ok true)) :
    ((zVal f).map (Int.castRingHom (ZMod (modulus m)))).Separable := by
  have rep := reduced_rep hr fit image
  have pos := (Fact.out : (modulus m).Prime).pos
  rw [← rep.2.2.2]
  exact field_separable_sound ops hints pos ⟨rep.1,rep.2.1,rep.2.2.1,rfl⟩ hr sep

/-- Replay of one monic part proves irreducibility of its exact image,
not of whatever polynomial the producer supplied in its place. -/
theorem reduced_monic_irreducible {H : Type} (ops : field.FieldHints H) (hints : H)
    {f : ZP} {img one x : MP} {m : M} [Fact (modulus m).Prime] {run : Exec}
    (hr : ready (some run)) (fit : Fits (fun x => valid x ∧ limbs x < Usize.max) f.coefficients.val)
    (monic : (zVal f).Monic) (pos : 0 < (zVal f).natDegree)
    (image : image.«matches» f img m.value run = ok (.Ok true))
    (ho : mRep m 1 one) (hx : mRep m X x)
    {tests : Usize} (ht : tests.val = (zVal f).natDegree / 2)
    (frob : field.accepts ops img one x m.value tests hints run = ok (.Ok true)) :
    Irreducible ((zVal f).map (Int.castRingHom (ZMod (modulus m)))) := by
  have rep := reduced_rep hr fit image
  have d : (mVal m img).natDegree = (zVal f).natDegree := by rw [rep.2.2.2,monic.natDegree_map]
  rw [← rep.2.2.2]
  exact field_accepts_sound ops hints ⟨rep.1,rep.2.1,rep.2.2.1,rfl⟩ ho hx hr rfl
    (by rwa [d]) (by rwa [d]) frob

/-- Storage bounds for the norm and prime-power arithmetic. The proof
of the bound depends on the extracted verdict, not on a norm estimate
or on the search algorithm producing the factors. -/
structure LiftModulusRoom (xs : List Z) (p : U64) (half : Usize) : Prop where
  norm : ∀ n x, ∀ h : n < xs.length, valid x →
    value x = prefixNorm xs n → room x ∧
      ∀ a, valid a → value a = ((value xs[n]).natAbs : ℤ) → room a
  doubling : ∀ x k, valid x →
    2^k * value x = 2 * (2^half.val * (coefficientL1 (dense value xs) : ℤ)) → room x
  power : ∀ x prime, valid x → valid prime → value prime = (p.val : ℤ) →
    (∃ k : ℕ, 0 < k ∧ value x = (p.val : ℤ)^k) →
    value x ≤ 2 * (2^half.val * (coefficientL1 (dense value xs) : ℤ)) →
    limbs x + limbs prime < Usize.max

private theorem bounded_l1 (xs : List Z) (fits : Fits (ZB 33) xs) (len : xs.length ≤ 33) :
    coefficientL1 (dense value xs) < weight 34 := by
  have sumBound {ys : List ℕ} (h : ∀ x ∈ ys, x ≤ weight 33) : ys.sum ≤ ys.length * weight 33 := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have head := h y List.mem_cons_self
      have tail := ih (fun x hx => h x (List.mem_cons_of_mem y hx))
      simp only [List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
      omega
  rw [dense_coefficient_norm]
  have le := sumBound (ys := xs.map fun x => (value x).natAbs) (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hy
    exact ((limbs_bound _).trans_le (weight_mono (fits i hi).2)).le)
  rw [List.length_map] at le
  have lt : 33 * weight 33 < weight 34 := by
    rw [show 34 = 1 + 33 by decide,weight_add]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by unfold weight; positivity)
  exact (le.trans (Nat.mul_le_mul_right _ len)).trans_lt lt

private theorem bounded_modulus_room (xs : List Z) (p : U64) (half : Usize)
    (fits : Fits (ZB 33) xs) (len : xs.length ≤ 33) (small : half.val ≤ 16) :
    LiftModulusRoom xs p half := by
  have l1 := bounded_l1 xs fits len
  let target : ℕ := 2 * (2^half.val * coefficientL1 (dense value xs))
  have lt : target < weight 35 := by
    have pow : 2^half.val ≤ 2^16 := Nat.pow_le_pow_right (by decide) small
    have product := Nat.mul_le_mul pow l1.le
    have const : 2 * (2^16 * weight 34) < weight 35 := by
      rw [show 35 = 1 + 34 by decide,weight_add,← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by decide) (by unfold weight; positivity)
    exact (Nat.mul_le_mul_left 2 product).trans_lt const
  have vtarget : (target : ℤ) = 2 * (2^half.val * (coefficientL1 (dense value xs) : ℤ)) := by
    simp [target]
  have sumRep (ys : List Z) : ((ys.map fun x => ((value x).natAbs : ℤ)).sum) =
      ((ys.map fun x => (value x).natAbs).sum : ℤ) := by
    simp [Nat.cast_list_sum,Function.comp_def]
  have roomOf {x : Z} (hx : valid x) (lt : (value x).natAbs < weight 35) : room x :=
    has_room ((limbs_le hx lt).trans_lt (by have := min_usize_max; omega))
  constructor
  · intro n x h vx ex
    have sub : ((xs.take n).map fun x => (value x).natAbs).sum ≤ coefficientL1 (dense value xs) := by
      rw [dense_coefficient_norm]
      conv_rhs => rw [← List.take_append_drop n xs,List.map_append,List.sum_append]
      exact Nat.le_add_right _ _
    have nx : (value x).natAbs < weight 35 := by
      rw [ex,prefixNorm,sumRep,Int.natAbs_natCast]
      exact (sub.trans_lt l1).trans_le (weight_mono (by decide))
    refine ⟨roomOf vx nx,fun a va ea => roomOf va ?_⟩
    rw [ea,Int.natAbs_natCast]
    exact ((limbs_bound _).trans_le (weight_mono (fits n h).2)).trans_le (weight_mono (by decide))
  · intro x k vx e
    have a := congrArg Int.natAbs (e.trans vtarget.symm)
    rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at a
    change 2^k * (value x).natAbs = target at a
    have one : 0 < 2^k := by positivity
    exact roomOf vx ((Nat.le_mul_of_pos_left _ one).trans_lt (a ▸ lt))
  · intro x prime vx vp pe power le
    obtain ⟨k,_,eq⟩ := power
    have nn : 0 ≤ value x := by rw [eq]; positivity
    have ax : (value x).natAbs ≤ target := by
      rw [← vtarget] at le
      have e := Int.natAbs_of_nonneg nn
      omega
    have lx := limbs_le vx (ax.trans_lt lt)
    have lp : limbs prime ≤ 1 := by
      apply limbs_le vp
      rw [pe, Int.natAbs_natCast]
      change p.val < 2^64
      scalar_tac
    have wide := min_usize_max
    omega

/-- Successful responses from the extracted phases of bounded prime-power
replay. The adapter supplies the readings and the index-width bound. -/
structure ZassenhausReplay (f : ZP) where
  H : Type
  ops : field.FieldHints H
  hints : H
  m : M
  run : Exec
  parts : Aeneas.Std.Slice ZP
  half : Usize
  img : MP
  one : MP
  x : MP
  modu : Z
  readyRun : ready (some run)
  positive : 0 < (zVal f).natDegree
  halfEq : half.val = (zVal f).natDegree / 2
  validF : zValid f
  boundedF : capacity.bounded f 33#usize 2048#u64 = ok true
  primeCheck : prime.small_prime m.value = ok true
  inputImage : image.«matches» f img m.value run = ok (.Ok true)
  length : img.coefficients.val.length = f.coefficients.val.length
  sep : field.separable ops img hints run = ok (.Ok true)
  ho : mRep m 1 one
  hx : mRep m X x
  inputs : ∀ q ∈ parts.val, zValid q ∧ (zVal q).Monic ∧ 0 < (zVal q).natDegree ∧
    capacity.bounded q 33#usize 4096#u64 = ok true ∧
    ∃ fieldImage tests, image.«matches» q fieldImage m.value run = ok (.Ok true) ∧
      tests.val = (zVal q).natDegree / 2 ∧
      field.accepts ops fieldImage one x m.value tests hints run = ok (.Ok true)
  modulusBits : ∃ bits, Integer.bit_length modu = ok bits ∧ bits.val ≤ 4096
  liftedModulus : bound.lift_modulus f.coefficients.deref m.value half run = ok (.Ok (some modu))
  platform : System.Platform.numBits = 64 ∨ f.coefficients.val.length ≤ 21
  accept : lifted.accepts f parts modu half run = ok (.Ok true)

/-- No assertion about the correctness of the hint producer is needed to
use this replay for the irreducibility premise of a public claim. -/
theorem ZassenhausReplay.sound {f : ZP} (h : ZassenhausReplay f) :
    Irreducible ((zVal f).map (Int.castRingHom ℚ)) := by
  let : Fact (modulus h.m).Prime := ⟨small_prime_sound h.m.value h.primeCheck⟩
  have sizeFit {q : ZP} {n : ℕ} (fits : Fits (ZB n) q.coefficients.val) (small : n ≤ 65) :
      Fits (fun x => valid x ∧ limbs x < Usize.max) q.coefficients.val := by
    intro j hj
    obtain ⟨v,b⟩ := fits j hj
    have wide := min_usize_max
    exact ⟨v,by omega⟩
  obtain ⟨lenF,capF⟩ := bounded_sound h.validF h.boundedF
  change f.coefficients.val.length ≤ 33 at lenF
  have fitF := sizeFit capF (by decide)
  have rep := reduced_rep h.readyRun fitF h.inputImage
  have lc := image_leading_ne_zero h.validF h.positive ⟨rep.1,rep.2.1,rep.2.2.1,rfl⟩ rep.2.2.2 h.length
  have fsep := reduced_separable h.ops h.hints h.readyRun fitF h.inputImage h.sep
  have irr : ∀ q ∈ h.parts.val, Irreducible ((zVal q).map (Int.castRingHom (ZMod (modulus h.m)))) := by
    intro q mq
    obtain ⟨vq,monic,pos,fit,s,tests,hi,ht,hf⟩ := h.inputs q mq
    have fits := sizeFit (bounded_sound vq fit).2 (by decide)
    exact reduced_monic_irreducible h.ops h.hints h.readyRun fits monic pos hi h.ho h.hx ht hf
  have short : h.half.val ≤ 16 := by
    have deg := dense_degree h.validF.2 (by
      have pos := h.positive
      by_contra! e
      have nil : f.coefficients.val = [] := List.length_eq_zero_iff.mp (by omega)
      simp [zVal,nil,dense,part] at pos)
    have d : (zVal f).natDegree = f.coefficients.val.length - 1 := natDegree_eq_of_degree_eq_some deg
    have cap := h.halfEq
    omega
  have bounds := bounded_modulus_room f.coefficients.val h.m.value h.half capF lenF short
  obtain ⟨vm,k,hk,eq,enough⟩ := lift_modulus_sound f.coefficients.deref
    (by simpa [alloc.vec.Vec.deref] using h.validF.1) h.m.value h.half h.run h.readyRun
    (by simpa only [alloc.vec.Vec.deref,Slice.from_val] using bounds.norm)
    (by simpa only [alloc.vec.Vec.deref,Slice.from_val] using bounds.doubling)
    (by simpa only [alloc.vec.Vec.deref,Slice.from_val] using bounds.power) h.liftedModulus
  obtain ⟨bits,read,small⟩ := h.modulusBits
  have sz : limbs h.modu < Usize.max := by have wide := min_usize_max; have cap := bit_length_bounds read; omega
  exact lifted_accepts_sound hk vm sz eq h.readyRun h.validF capF h.platform h.parts h.half h.positive h.halfEq
    lc (fun q hq => (h.inputs q hq).1) (fun q hq => (h.inputs q hq).2.1) irr fsep
    (by simpa [h.halfEq,modulus,alloc.vec.Vec.deref,zVal] using enough) h.accept

end Verin.Verified.Checking.Structure
