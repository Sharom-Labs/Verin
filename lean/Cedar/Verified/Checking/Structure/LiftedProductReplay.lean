module
public import Cedar.Verified.Checking.Structure.LiftedTraversal
import all Aeneas.Std.Array.ArraySlice
import all Cedar.Extracted.Checking.Gaussian

@[expose] public noncomputable section
namespace Cedar.Verified.Checking.Structure
open Aeneas Std Result WP Polynomial Cedar.Verified.Poly Cedar.Verified.Returned cedar_arithmetic integer
open cedar_polynomials.univariate.integer cedar_checking.core.irreducible.lifted

private theorem same_integer_polynomial (l r : ZP)
    (eq : IntegerPolynomial.Insts.CoreCmpPartialEqIntegerPolynomial.eq l r = ok true) :
    zVal l = zVal r := by
  unfold IntegerPolynomial.Insts.CoreCmpPartialEqIntegerPolynomial.eq
    alloc.vec.partial_eq.PartialEqVec.eq at eq
  by_cases n : l.coefficients.length = r.coefficients.length
  · simp only [n,ite_true] at eq
    have lens : l.coefficients.val.length = r.coefficients.val.length := by scalar_tac
    have validEq := core.slice.cmp.allM_pairs_eq_spec _ integer_equal
      l.coefficients.val r.coefficients.val lens
    have h := (post validEq eq).mp rfl
    simp [zVal,h]
  · simp [n] at eq

private theorem passedFlow {A B E : Type} {x : Result (core.result.Result A E)}
    {k : core.result.Result A E → Result B} {b : B} (h : Std.bind x k = ok b)
    (bad : ∀ e, k (.Err e) ≠ ok b) : ∃ a, x = ok (.Ok a) ∧ k (.Ok a) = ok b := by
  obtain ⟨r,hr,checked⟩ := splitBind h
  cases r with
  | Err e => exact (bad e checked).elim
  | Ok a => exact ⟨a,hr,checked⟩

private def liftedMap (m : ℕ) (p : ZP) := (zVal p).map (Int.castRingHom (ZMod m))

private theorem centered_mult_step {m : ℕ} (large : 1 < m)
    {modu : Z} (vm : valid modu) (size : limbs modu < Usize.max) (mv : value modu = (m : ℤ))
    {run : Exec} (hr : ready (some run)) {f l r v : ZP}
    (vl : LiftedValid m l) (vr : LiftedValid m r) (space : LiftedRoom f l r modu run)
    (checked : centered_product l r modu run = ok (.Ok v)) :
    LiftedValid m v ∧ liftedMap m v = liftedMap m l * liftedMap m r := by
  obtain ⟨a,b,_,fitl,fitr,_,cap,_⟩ := space.fits
  obtain ⟨validV,range,residue⟩ := centered_product_sound vm size mv (by omega) run hr
    fitl fitr cap space.lengths space.product checked
  have unit := (centered_product_degree large vl.2 vr.2 range residue).2
  exact ⟨⟨validV,unit⟩,residue.trans (Polynomial.map_mul _)⟩

private theorem matches_product_loop_sound {m : ℕ} (large : 1 < m)
    {modu : Z} (vm : valid modu) (size : limbs modu < Usize.max) (mv : value modu = (m : ℤ))
    {run : Exec} (hr : ready (some run)) {f acc : ZP} (va : LiftedValid m acc)
    (parts : Aeneas.Std.Slice ZP) (vp : ∀ q ∈ parts.val, LiftedValid m q)
    (space : ∀ l r, LiftedValid m l → LiftedValid m r → LiftedRoom f l r modu run)
    (i : Usize) (checked : matches_product_loop f parts modu run acc i = ok (.Ok true)) :
    liftedMap m f = liftedMap m acc * ((parts.val.drop i.val).map (liftedMap m)).prod := by
  unfold matches_product_loop at checked
  refine loopOk (fun s => matches_product_loop.body f parts modu run s.1 s.2)
    (fun s r => r = .Ok true → LiftedValid m s.1 →
      liftedMap m f = liftedMap m s.1 * ((parts.val.drop s.2.val).map (liftedMap m)).prod)
    ?_ ?_ (acc,i) (.Ok true) checked rfl va
  · rintro ⟨a,i⟩ r h rfl _
    unfold matches_product_loop.body at h
    by_cases live : i < parts.len
    · simp only [live,ite_true,core.result.Result.Insts.CoreOpsTry.branch] at h
      obtain ⟨q,hq,h⟩ := splitBind h
      obtain ⟨a,ha,h⟩ := passedFlow h (by simp
        [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
      simp only [bind_ok] at h
      obtain ⟨j,hj,h⟩ := splitBind h
      simp at h
    · have len : parts.val.length ≤ i.val := by scalar_tac
      simp only [live,ite_false] at h
      obtain ⟨b,hb,h⟩ := splitBind h
      have e : b = true := by simpa using h
      subst b
      have aq := same_integer_polynomial a f hb
      simp [List.drop_of_length_le len,liftedMap,aq]
  · rintro ⟨a,i⟩ ⟨b,j⟩ r h ih eq va
    unfold matches_product_loop.body at h
    by_cases live : i < parts.len
    · have idx : i.val < parts.val.length := by scalar_tac
      simp only [live,ite_true,core.result.Result.Insts.CoreOpsTry.branch] at h
      obtain ⟨g,hg,h⟩ := splitBind h
      unfold Aeneas.Std.Slice.index_usize at hg
      rw [Aeneas.Std.Slice.getElem?_Usize_eq,List.getElem?_eq_getElem idx] at hg
      have eg : parts.val[i.val] = g := by simpa using hg
      have vg := vp g (eg ▸ List.getElem_mem idx)
      obtain ⟨next,hn,h⟩ := passedFlow h (by simp
        [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
      simp only [bind_ok] at h
      obtain ⟨k,hk,h⟩ := splitBind h
      have e : next = b ∧ k = j := by simpa using h
      rcases e with ⟨rfl,rfl⟩
      have add := UScalar.add_equiv i 1#usize
      rw [hk] at add
      have step : k.val = i.val+1 := add.2.1
      obtain ⟨validNext,residue⟩ := centered_mult_step large vm size mv hr va vg (space _ _ va vg) hn
      change liftedMap m f = liftedMap m a * ((parts.val.drop i.val).map (liftedMap m)).prod
      rw [List.drop_eq_getElem_cons idx,eg,List.map_cons,List.prod_cons,← step,
        ih eq validNext,residue,mul_assoc]
    · simp only [live,ite_false] at h
      obtain ⟨b,hb,h⟩ := splitBind h
      simp at h

/-- The centered product fold checks the scaled lift congruence without
trusting the producer's Hensel iterations or multiplication. -/
theorem matches_product_sound {m : ℕ} (large : 1 < m)
    {modu : Z} (vm : valid modu) (size : limbs modu < Usize.max) (mv : value modu = (m : ℤ))
    {run : Exec} (hr : ready (some run)) {f init : ZP} (vi : LiftedValid m init)
    (parts : Aeneas.Std.Slice ZP) (vp : ∀ q ∈ parts.val, LiftedValid m q)
    (space : ∀ l r, LiftedValid m l → LiftedValid m r → LiftedRoom f l r modu run)
    (checked : matches_product f init parts modu run = ok (.Ok true)) :
    (zVal f).map (Int.castRingHom (ZMod m)) =
      ((zVal init) * (parts.val.map zVal).prod).map (Int.castRingHom (ZMod m)) := by
  unfold matches_product at checked
  obtain ⟨copy,hc,checked⟩ := splitBind checked
  have e := post (zClonePoly init) hc
  subst copy
  have h := matches_product_loop_sound large vm size mv hr vi parts vp space 0#usize checked
  simp only [show (0#usize).val = 0 from rfl,List.drop_zero] at h
  rw [Polynomial.map_mul,Polynomial.map_list_prod,List.map_map]
  exact h

/-- The extracted integer verdict includes both the congruence and the
complete half-degree exclusion, with the initial scale read from `f`. -/
theorem lifted_accepts_sound {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    {modu : Z} (vm : valid modu) (size : limbs modu < Usize.max) (mv : value modu = (↑(p^k : ℕ) : ℤ))
    {run : Exec} (readyRun : ready (some run)) {f : ZP} (tf : zValid f)
    {n : ℕ} (fits : Fits (ZB n) f.coefficients.val)
    (room : ∀ l r, LiftedValid (p^k) l → LiftedValid (p^k) r → LiftedRoom f l r modu run)
    (parts : Aeneas.Std.Slice ZP) (half : Usize)
    (positive : 0 < (zVal f).natDegree) (cap : half.val = (zVal f).natDegree / 2)
    (lc : ((zVal f).leadingCoeff : ZMod p) ≠ 0)
    (vp : ∀ q ∈ parts.val, zValid q) (monic : ∀ q ∈ parts.val, (zVal q).Monic)
    (irr : ∀ q ∈ parts.val, Irreducible ((zVal q).map (Int.castRingHom (ZMod p))))
    (sep : ((zVal f).map (Int.castRingHom (ZMod p))).Separable)
    (bound : 2 * (2^((zVal f).natDegree / 2) * coefficientL1 (zVal f)) < p^k)
    (accepted : cedar_checking.core.irreducible.lifted.accepts f parts modu half run = ok (.Ok true)) :
    Irreducible ((zVal f).map (Int.castRingHom ℚ)) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have big : 1 < p^k := one_lt_pow₀ hp hk.ne'
  simp only [cedar_checking.core.irreducible.lifted.accepts,core.result.Result.Insts.CoreOpsTry.branch] at accepted
  obtain ⟨lead,hlead,accepted⟩ := splitBind accepted
  have lf : 0 < f.coefficients.val.length := by
    by_contra! none
    have nil : f.coefficients.val = [] := List.length_eq_zero_iff.mp (by omega)
    simp [zVal,nil,dense,part] at positive
  have len : f.coefficients.val.length = f.coefficients.val.length - 1 + 1 := by omega
  obtain ⟨fl,_,lval,_⟩ := post (zLead f tf.2 len fits) hlead
  obtain ⟨init,hinit,accepted⟩ := splitBind accepted
  obtain ⟨vi,iz⟩ := post (zConstant lead fl.1) hinit
  rw [lval] at iz
  have initValid : LiftedValid (p^k) init :=
    ⟨vi,by rw [iz,leadingCoeff_C]; exact lift_leading_unit lc⟩
  have partValid : ∀ q ∈ parts.val, LiftedValid (p^k) q := by
    intro q mq
    exact ⟨vp q mq,by rw [(monic q mq).leadingCoeff,Int.cast_one]; exact isUnit_one⟩
  obtain ⟨b,hproduct,accepted⟩ := Checking.passed accepted (by simp
    [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  cases b with
  | false => simp at accepted
  | true =>
    simp only [bind_ok] at accepted
    have prod := (matches_product_sound big vm size mv readyRun initValid parts partValid room hproduct).symm
    rw [iz] at prod
    exact lifted_excludes_sound hk vm size mv readyRun tf room parts half positive cap lc vi iz
      vp monic irr sep prod bound accepted

end Cedar.Verified.Checking.Structure
