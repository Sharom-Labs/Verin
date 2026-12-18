module
public import Cedar.Verified.Checking.Structure.IntegerImage
public import Cedar.Verified.Checking.Structure.FieldReplay
public import Cedar.Verified.Checking.Structure.PrimeReplay
public import Cedar.Verified.Checking.Structure.LiftModulus
public import Cedar.Verified.Checking.Structure.LiftedProductReplay

@[expose] public noncomputable section
namespace Cedar.Verified.Checking.Structure
open Aeneas Std Result WP Polynomial Cedar.Verified.Poly Cedar.Verified.Returned
open cedar_arithmetic integer cedar_checking.core.irreducible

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
    (room : FieldRoom ops hints m img run)
    (sep : field.separable ops img hints run = ok (.Ok true)) :
    ((zVal f).map (Int.castRingHom (ZMod (modulus m)))).Separable := by
  have rep := reduced_rep hr fit image
  have pos := (Fact.out : (modulus m).Prime).pos
  rw [← rep.2.2.2]
  exact field_separable_sound ops hints pos ⟨rep.1,rep.2.1,rep.2.2.1,rfl⟩ hr room sep

/-- Replay of one monic part proves irreducibility of its exact image,
not of whatever polynomial the producer supplied in its place. -/
theorem reduced_monic_irreducible {H : Type} (ops : field.FieldHints H) (hints : H)
    {f : ZP} {img one x : MP} {m : M} [Fact (modulus m).Prime] {run : Exec}
    (hr : ready (some run)) (fit : Fits (fun x => valid x ∧ limbs x < Usize.max) f.coefficients.val)
    (monic : (zVal f).Monic) (pos : 0 < (zVal f).natDegree)
    (image : image.«matches» f img m.value run = ok (.Ok true))
    (room : FieldRoom ops hints m img run) (ho : mRep m 1 one) (hx : mRep m X x)
    {tests : Usize} (ht : tests.val = (zVal f).natDegree / 2)
    (frob : field.accepts ops img one x m.value tests hints run = ok (.Ok true)) :
    Irreducible ((zVal f).map (Int.castRingHom (ZMod (modulus m)))) := by
  have rep := reduced_rep hr fit image
  have d : (mVal m img).natDegree = (zVal f).natDegree := by rw [rep.2.2.2,monic.natDegree_map]
  rw [← rep.2.2.2]
  exact field_accepts_sound ops hints ⟨rep.1,rep.2.1,rep.2.2.1,rfl⟩ ho hx hr room rfl
    (by rwa [d]) (by rwa [d]) frob

/-- Storage contracts for the norm and prime-power arithmetic. The proof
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

/-- A successful replay over the bounded prime path proves rational
irreducibility. Integer and modular hints need only satisfy ordinary
storage contracts: their mathematical claims are checked independently. -/
theorem zassenhaus_checked_sound {H : Type} (ops : field.FieldHints H) (hints : H)
    {f : ZP} {img one x : MP} (m : M) {run : Exec} (hr : ready (some run))
    (parts : Aeneas.Std.Slice ZP) (half : Usize)
    (positive : 0 < (zVal f).natDegree) (cap : half.val = (zVal f).natDegree / 2)
    (tf : zValid f) {n : ℕ} (capF : Fits (ZB n) f.coefficients.val)
    (fitF : Fits (fun x => valid x ∧ limbs x < Usize.max) f.coefficients.val)
    (prime : prime.small_prime m.value = ok true)
    (inputImage : image.«matches» f img m.value run = ok (.Ok true))
    (length : img.coefficients.val.length = f.coefficients.val.length)
    (fieldRoom : FieldRoom ops hints m img run)
    (sep : field.separable ops img hints run = ok (.Ok true))
    (ho : mRep m 1 one) (hx : mRep m X x)
    (inputs : ∀ q ∈ parts.val, zValid q ∧ (zVal q).Monic ∧ 0 < (zVal q).natDegree ∧
      Fits (fun x => valid x ∧ limbs x < Usize.max) q.coefficients.val ∧
      ∃ fieldImage tests, image.«matches» q fieldImage m.value run = ok (.Ok true) ∧
        FieldRoom ops hints m fieldImage run ∧ tests.val = (zVal q).natDegree / 2 ∧
        field.accepts ops fieldImage one x m.value tests hints run = ok (.Ok true))
    (bounds : LiftModulusRoom f.coefficients.val m.value half)
    {modu : Z} (size : limbs modu < Usize.max)
    (liftedModulus : bound.lift_modulus f.coefficients.deref m.value half run = ok (.Ok (some modu)))
    (subsetRoom : ∀ k, value modu = (↑((modulus m)^k : ℕ) : ℤ) →
      ∀ l r, LiftedValid ((modulus m)^k) l → LiftedValid ((modulus m)^k) r → LiftedRoom f l r modu run)
    (accept : lifted.accepts f parts modu half run = ok (.Ok true)) :
    Irreducible ((zVal f).map (Int.castRingHom ℚ)) := by
  let : Fact (modulus m).Prime := ⟨small_prime_sound m.value prime⟩
  have rep := reduced_rep hr fitF inputImage
  have lc := image_leading_ne_zero tf positive ⟨rep.1,rep.2.1,rep.2.2.1,rfl⟩ rep.2.2.2 length
  have fsep := reduced_separable ops hints hr fitF inputImage fieldRoom sep
  have irr : ∀ q ∈ parts.val, Irreducible ((zVal q).map (Int.castRingHom (ZMod (modulus m)))) := by
    intro q mq
    obtain ⟨_,monic,pos,fit,s,tests,hi,room,ht,hf⟩ := inputs q mq
    exact reduced_monic_irreducible ops hints hr fit monic pos hi room ho hx ht hf
  obtain ⟨vm,k,hk,eq,enough⟩ := lift_modulus_sound f.coefficients.deref
    (by simpa [alloc.vec.Vec.deref] using tf.1) m.value half run hr
    (by simpa only [alloc.vec.Vec.deref,Slice.from_val] using bounds.norm)
    (by simpa only [alloc.vec.Vec.deref,Slice.from_val] using bounds.doubling)
    (by simpa only [alloc.vec.Vec.deref,Slice.from_val] using bounds.power) liftedModulus
  exact lifted_accepts_sound hk vm size eq hr tf capF (subsetRoom k eq) parts half positive cap
    lc (fun q hq => (inputs q hq).1) (fun q hq => (inputs q hq).2.1) irr fsep
    (by simpa [cap,modulus,alloc.vec.Vec.deref,zVal] using enough) accept

end Cedar.Verified.Checking.Structure
