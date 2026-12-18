module
public import Cedar.Verified.Checking.Structure.LiftedReplay
public import Cedar.Verified.Checking.Structure.Zassenhaus
public import Cedar.Verified.Poly.Degree
import all Cedar.Extracted.Checking.Gaussian

@[expose] public noncomputable section
namespace Cedar.Verified.Checking.Structure
open Aeneas Std Result WP Polynomial Cedar.Verified.Returned Cedar.Verified.Poly cedar_arithmetic integer
open cedar_checking.core.irreducible.lifted cedar_checking.core.irreducible.traversal

def LiftedValid (m : ℕ) (p : ZP) : Prop :=
  zValid p ∧ IsUnit ((zVal p).leadingCoeff : ZMod m)

def LiftedExcluded (m : ℕ) (f c : ZP) : Prop :=
  (∀ i, -(m : ℤ) < 2 * (zVal c).coeff i ∧ 2 * (zVal c).coeff i ≤ m) ∧
  ¬ (zVal c).map (Int.castRingHom ℚ) ∣ (zVal f).map (Int.castRingHom ℚ)

/-- Resource bounds for the exact schoolbook product and nondivisibility replay. -/
structure LiftedRoom (f l r : ZP) (modu : Z) (run : Exec) : Prop where
  fits : ∃ a b c, Fits (ZB a) l.coefficients.val ∧ Fits (ZB b) r.coefficients.val ∧
    Fits (ZB c) f.coefficients.val ∧ workspace (rowCost a b l.coefficients.val.length) ∧
    (∀ q, centered_product l r modu run = ok (.Ok q) → ∃ d,
      Fits (ZB d) q.coefficients.val ∧ workspace (allowance c d
        (pivots f.coefficients.val.length q.coefficients.val.length)))
  lengths : l.coefficients.val.length + r.coefficients.val.length + 4096 ≤ Usize.max
  product : ∀ p, cedar_polynomials.univariate.integer.arithmetic.IntegerPolynomial.multiply_schoolbook l r run =
    ok (.Ok p) → Fits (fun x => valid x ∧ limbs x < Usize.max) p.coefficients.val

/-- Connect subset enumeration to the dense integer replay. -/
def lifted_recombination_spec {A : Type} {ops : Recombination A ZP ErrorP} {a : A}
    {m : ℕ} (large : 1 < m) {modu : Z} (vm : valid modu)
    (size : limbs modu < Usize.max) (mv : value modu = (m : ℤ))
    {run : Exec} (readyRun : ready (some run)) {f : ZP} (tf : zValid f)
    (degrees : ∀ p, LiftedValid m p → ∀ i, ops.degree a p = ok i → i.val = (zVal p).natDegree)
    (calls : ∀ l r c, LiftedValid m l → LiftedValid m r →
      ops.extend_and_exclude a l r = ok (.Ok (some c)) →
        LiftedRoom f l r modu run ∧ extend_and_exclude f l r modu run = ok (.Ok (some c))) :
    RecombinationSpec ZP ErrorP (ZMod m)[X] ops a where
  valid := LiftedValid m
  degree p := (zVal p).natDegree
  value p := (zVal p).map (Int.castRingHom (ZMod m))
  excluded := LiftedExcluded m f
  degree_ok := degrees
  extend_ok := by
    intro l r c hl hr success
    obtain ⟨⟨⟨a,b,k,fl,fr,ff,cap,div⟩,sz,room⟩,checked⟩ := calls l r c hl hr success
    obtain ⟨vc,degree,unit,bounds,residue,nondiv⟩ := extend_and_exclude_sound vm large size mv run
      readyRun ff tf.2 fl fr cap sz room hl.2 hr.2 div checked
    exact ⟨⟨vc,unit⟩,degree,residue.trans (Polynomial.map_mul _),bounds,nondiv⟩

open Exclusion.Insts in
abbrev liftOps :=
  Cedar_checkingCoreIrreducibleTraversalRecombinationIntegerPolynomialPolynomialError

/-- Instantiate the coverage specification with the concrete adapter extracted
from Rust. Only capacity (not arithmetic facts or coverage) is supplied. -/
def checked_lifted_spec {m : ℕ} (large : 1 < m) {modu : Z} (vm : valid modu)
    (size : limbs modu < Usize.max) (mv : value modu = (m : ℤ))
    {run : Exec} (readyRun : ready (some run)) {f : ZP} (tf : zValid f)
    (room : ∀ l r, LiftedValid m l → LiftedValid m r → LiftedRoom f l r modu run) :
    RecombinationSpec ZP ErrorP (ZMod m)[X] liftOps ⟨f,modu,run⟩ :=
  lifted_recombination_spec large vm size mv readyRun tf (by
    intro p hp i h
    change (do
      let d ← cedar_polynomials.univariate.integer.IntegerPolynomial.degree p
      ok (core.option.Option.unwrap_or d 0#usize)) = ok i at h
    obtain ⟨d,hd,eq⟩ := splitBind h
    have e : core.option.Option.unwrap_or d 0#usize = i := by simpa using eq
    have hd' := post (zDegree p hp.1.2) hd
    cases d with
    | none => simp [← e,hd'.2]
    | some j =>
      have degree := natDegree_eq_of_degree_eq_some hd'.2
      simp [← e,degree])
    (fun l r _ hl hr checked => ⟨room l r hl hr,checked⟩)

/-- The concrete subset adapter discharges every subset exclusion of the
Zassenhaus theorem, requiring only the independent checks on inputs and
on the lifted product. -/
theorem lifted_excludes_sound {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    {modu : Z} (vm : valid modu) (size : limbs modu < Usize.max) (mv : value modu = (↑(p^k : ℕ) : ℤ))
    {run : Exec} (readyRun : ready (some run)) {f init : ZP} (tf : zValid f)
    (room : ∀ l r, LiftedValid (p^k) l → LiftedValid (p^k) r → LiftedRoom f l r modu run)
    (parts : Aeneas.Std.Slice ZP) (half : Usize)
    (positive : 0 < (zVal f).natDegree) (cap : half.val = (zVal f).natDegree / 2)
    (lc : ((zVal f).leadingCoeff : ZMod p) ≠ 0)
    (vi : zValid init) (ei : zVal init = C (zVal f).leadingCoeff)
    (vp : ∀ q ∈ parts.val, zValid q) (monic : ∀ q ∈ parts.val, (zVal q).Monic)
    (irr : ∀ q ∈ parts.val, Irreducible ((zVal q).map (Int.castRingHom (ZMod p))))
    (sep : ((zVal f).map (Int.castRingHom (ZMod p))).Separable)
    (prod : (C (zVal f).leadingCoeff * (parts.val.map zVal).prod).map (Int.castRingHom (ZMod (p^k))) =
      (zVal f).map (Int.castRingHom (ZMod (p^k))))
    (bound : 2 * (2^((zVal f).natDegree / 2) * coefficientL1 (zVal f)) < p^k)
    (accepted : cedar_checking.core.irreducible.lifted.excludes f modu run parts init half = ok (.Ok true)) :
    Irreducible ((zVal f).map (Int.castRingHom ℚ)) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have big : 1 < p^k := one_lt_pow₀ hp hk.ne'
  let spec := checked_lifted_spec big vm size mv readyRun tf room
  refine zassenhaus_of_traversal hk positive lc spec parts zVal half cap ?_ ?_ ?_ ?_
    monic irr sep prod bound accepted ?_
  · exact ⟨vi,by rw [ei,leadingCoeff_C]; exact lift_leading_unit lc⟩
  · change (zVal init).natDegree = 0
    rw [ei,natDegree_C]
  · change (zVal init).map _ = _
    rw [ei,map_C]
    rfl
  · intro q mq
    refine ⟨⟨vp q mq,?_⟩,rfl,rfl⟩
    rw [(monic q mq).leadingCoeff,Int.cast_one]
    exact isUnit_one
  · intro c hc
    exact ⟨rfl,hc⟩

end Cedar.Verified.Checking.Structure
