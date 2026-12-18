module
public import Cedar.Verified.Checking.Arithmetic
import all Cedar.Verified.Checking.Gaussian

/-! Principal powers on returning paths, using Stage 1's branch and domain lemmas. -/
public section
open Aeneas Std Result WP cedar_arithmetic integer rational
open cedar_checking.core.gaussian
namespace Cedar.Verified.Checking
open Poly (Exec)
open Returned

private theorem naturalOk {x z : Gaussian} (hx : Canonical x) (k : U64) (run : Exec)
    (h : Gaussian.natural_power x k run = ok (.Ok z)) :
    Canonical z ∧ denote z = denote x ^ k.val := by
  simp only [Gaussian.natural_power,one_mk,bind_ok,Gaussian.natural_power_loop] at h
  suffices Canonical z ∧ denote z = denote gOne * denote x ^ k.val by simpa [gOne_v] using this
  refine loopOk (fun p : U64 × Gaussian => Gaussian.natural_power_loop.body x run p.1 p.2)
    (fun p r => r = .Ok z → Canonical p.2 → Canonical z ∧ denote z = denote p.2 * denote x ^ p.1.val)
    ?_ ?_ (k,gOne) _ h rfl ⟨gOne_b.1.1,gOne_b.2.1⟩
  · rintro ⟨j,y⟩ _ hd rfl hy
    simp only [Gaussian.natural_power_loop.body,core.result.Result.Insts.CoreOpsTry.branch] at hd
    split at hd
    · obtain ⟨r,_,hd⟩ := splitBind hd
      cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hd
      obtain ⟨_,_,hd⟩ := splitBind hd
      simp at hd
    · rename_i hj
      simp at hd; subst z
      simpa [show j.val = 0 by scalar_tac] using hy
  · rintro ⟨j,y⟩ ⟨l,v⟩ _ hc ih rfl hy
    simp only [Gaussian.natural_power_loop.body,core.result.Result.Insts.CoreOpsTry.branch] at hc
    split at hc
    · obtain ⟨r,hr,hc⟩ := splitBind hc
      cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hc
      obtain ⟨_,hl,hc⟩ := splitBind hc
      simp at hc; obtain ⟨rfl,rfl⟩ := hc
      have sub : (j - 1#u64) ⦃ t => t.val + 1 = j.val ⦄ := by step; omega
      have eq := post sub hl
      obtain ⟨nv,ev⟩ := mulOk hy hx run hr
      obtain ⟨nz,ez⟩ := ih rfl nv
      exact ⟨nz,by dsimp at *; rw [ez,ev,← eq,pow_succ',mul_assoc]⟩
    · simp at hc

private theorem zeroEq (x : Gaussian) (hx : Canonical x) :
    Gaussian.is_zero x = ok (decide (denote x = 0)) :=
  zero_test (m := max (width x.real) (width x.imaginary)) x
    ⟨⟨hx.1,Nat.le_max_left _ _⟩,⟨hx.2,Nat.le_max_right _ _⟩⟩

private theorem integerOk {x : Gaussian} (hx : Canonical x) (p : I64) (run : Exec)
    {z : PowerResult} (h : Gaussian.integer_power x p run = ok (.Ok z)) :
    powerResult (denote x) (p.val : ℂ) (.Ok z) := by
  have pzero : p = 0#i64 ↔ p.val = 0 := by scalar_tac
  have re : (p.val : ℂ).re = (p.val : ℝ) := Complex.intCast_re _
  simp only [Gaussian.integer_power,pzero,zeroEq x hx,bind_ok,decide_eq_true_eq,one_mk,zero_mk,
    core.result.Result.Insts.CoreOpsTry.branch] at h
  split at h
  · rename_i e
    simp at h; subst z; simpa [e] using one_power (denote x)
  rename_i pne
  split at h
  · rename_i zx
    rw [zx]
    split at h <;> simp at h <;> subst z
    · apply zero_power; rw [re]; exact_mod_cast (show 0 < p.val by scalar_tac)
    · simp only [powerResult,Cedar.Rules.PowerDefined,ne_eq,not_true_eq_false,false_or]
      rw [re]
      exact not_or.mpr ⟨by exact_mod_cast pne,by exact_mod_cast (show ¬ 0 < p.val by scalar_tac)⟩
  rename_i xnz
  obtain ⟨lim,hl,h⟩ := splitBind h
  have negLim : (-. LARGEST_EXPONENT) ⦃ t => t = (-64)#i64 ⦄ := by
    simp only [LARGEST_EXPONENT]
    step; apply IScalar.eq_of_val_eq; scalar_tac
  have := post negLim hl; subst lim
  simp only [LARGEST_EXPONENT] at h
  split at h
  · simp at h; subst z; trivial
  split at h
  · simp at h; subst z; trivial
  split at h
  · obtain ⟨r,hr,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
    obtain ⟨nr,er⟩ := invOk hx xnz run hr
    simp at h
    obtain ⟨q,hq,h⟩ := splitBind h
    have neg : (-. p) ⦃ t => t.val = -p.val ⦄ := by step; omega
    have eq := post neg hq
    obtain ⟨j,hj,h⟩ := splitBind h
    have cast := post (IScalar.hcast_inBounds_spec .U64 q (by scalar_tac)) hj
    obtain ⟨v,hv,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
    simp at h; subst z
    obtain ⟨nv,ev⟩ := naturalOk nr j run hv
    refine ⟨nv.1,nv.2,Or.inl xnz,?_⟩
    rw [ev,er,inv_pow,Complex.cpow_intCast,show p.val = -(j.val : ℤ) by omega,zpow_neg,zpow_natCast]
  · obtain ⟨j,hj,h⟩ := splitBind h
    have cast := post (IScalar.hcast_inBounds_spec .U64 p (by scalar_tac)) hj
    obtain ⟨v,hv,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
    simp at h; subst z
    obtain ⟨nv,ev⟩ := naturalOk hx j run hv
    refine ⟨nv.1,nv.2,Or.inl xnz,?_⟩
    rw [ev,Complex.cpow_intCast,show p.val = (j.val : ℤ) by omega,zpow_natCast]

private theorem rootOk {x : Gaussian} (hx : Normal x.real) (q : I64) (qp : 1 < q.val)
    {r : Rational} (nr : Normal r) (run : Exec) (h : Gaussian.valid_root x q r run = ok (.Ok true)) :
    0 < ratValue r ∧ ratValue r ^ q.val.toNat = |ratValue x.real| := by
  simp only [Gaussian.valid_root,isZero _ nr,Rational.impl.numerator,ratNeg _ nr,
    bind_ok,decide_eq_true_eq,ratClone,real_mk,core.result.Result.Insts.CoreOpsTry.branch] at h
  split at h
  · simp at h
  rename_i rnz
  split at h
  · simp at h
  rename_i rnonneg
  refine ⟨_root_.lt_of_le_of_ne (le_of_not_gt rnonneg) (Ne.symm rnz),?_⟩
  obtain ⟨k,hk,h⟩ := splitBind h
  have cast := post (IScalar.hcast_inBounds_spec .U64 q (by scalar_tac)) hk
  have ke : k.val = q.val.toNat := by omega
  obtain ⟨w,hw,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  obtain ⟨nw,ew⟩ := naturalOk ⟨nr,zero_normal.1⟩ k run hw
  simp at h
  obtain ⟨a,ha,h⟩ := splitBind h
  obtain ⟨na,ea⟩ := post (ratAbs x.real hx) ha
  obtain ⟨b,hb,h⟩ := splitBind h
  have eq := post (rational_eq_spec w.real a nw.1 na) hb
  simp at h; subst b
  have e : (ratValue w.real : ℝ) = (denote (⟨r,zeroQ⟩ : Gaussian) ^ k.val).re := congrArg Complex.re ew
  rw [real_cast (⟨r,zeroQ⟩ : Gaussian) zeroQ_v,← Rat.cast_pow,Complex.ratCast_re,ke] at e
  have v : ratValue w.real = ratValue r ^ q.val.toNat := by
    exact_mod_cast (show (ratValue w.real : ℝ) = (ratValue r ^ q.val.toNat : ℚ) from e)
  simpa [v,ea] using eq

private theorem branchOk {base x : Gaussian} {a : ℂ} {p : I64} (hb : Canonical base)
    (bnz : denote base ≠ 0) (xnz : denote x ≠ 0) (branch : denote base ^ (p.val : ℂ) = denote x ^ a)
    (run : Exec) {z} (h : Gaussian.integer_power base p run = ok (.Ok z)) :
    powerResult (denote x) a (.Ok z) := by
  have result := integerOk hb p run h
  cases z with
  | Undefined => exact False.elim (result (Or.inl bnz))
  | NotExact => trivial
  | Value v => exact ⟨result.1,result.2.1,Or.inl xnz,result.2.2.2.trans branch⟩

private theorem realOk {x : Gaussian} (hx : Canonical x) (p q : I64) {candidate : Option Rational}
    (hc : ∀ r ∈ candidate, Normal r) (run : Exec) (xreal : ratValue x.imaginary = 0)
    (xnz : denote x ≠ 0) (qgt : 1 < q.val) {z}
    (h : Gaussian.real_power x p q candidate run = ok (.Ok z)) :
    powerResult (denote x) ((p.val : ℂ) / (q.val : ℂ)) (.Ok z) := by
  have qtwo : (q != 2#i64) = true ↔ q.val ≠ 2 := by scalar_tac
  simp only [Gaussian.real_power,Rational.impl.numerator,ratNeg _ hx.1,bind_ok,decide_eq_true_eq,qtwo,
    core.result.Result.Insts.CoreOpsTry.branch] at h
  by_cases neg : ratValue x.real < 0 <;> simp only [neg,ite_true,ite_false] at h
  · by_cases qt : q.val = 2
    · simp only [qt,ne_eq,not_true_eq_false,ite_false] at h
      cases candidate with
      | none => simp at h; subst z; trivial
      | some r =>
        have nr := hc r (by simp)
        obtain ⟨b,hb,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
        cases b
        · simp at h; subst z; trivial
        simp only [bind_ok,ite_true,rat_zero] at h
        obtain ⟨rp,root⟩ := rootOk hx.1 q qgt nr run hb
        have branch := checkedBranch x r q p xreal rp qgt true (by simp [neg]) (fun _ => qt) root
        have rnz : denote (⟨zeroQ,r⟩ : Gaussian) ≠ 0 := by
          intro e
          have eq : (ratValue r : ℝ) = 0 := congrArg Complex.im e
          exact rp.ne' (by exact_mod_cast eq)
        exact branchOk ⟨zero_normal.1,nr⟩ rnz xnz branch run h
    · simp [qt] at h; subst z; trivial
  · cases candidate with
    | none => simp at h; subst z; trivial
    | some r =>
      have nr := hc r (by simp)
      obtain ⟨b,hb,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
      cases b
      · simp at h; subst z; trivial
      simp only [bind_ok,ite_true,real_mk] at h
      obtain ⟨rp,root⟩ := rootOk hx.1 q qgt nr run hb
      have branch := checkedBranch x r q p xreal rp qgt false (by simp [neg]) (by simp) root
      have rnz : denote (⟨r,zeroQ⟩ : Gaussian) ≠ 0 := by
        intro e
        have eq : (ratValue r : ℝ) = 0 := congrArg Complex.re e
        exact rp.ne' (by exact_mod_cast eq)
      exact branchOk ⟨nr,zero_normal.1⟩ rnz xnz branch run h

/-- The partial counterpart of `power_spec`. No workspace, checkpoint or
    candidate-correctness assumption; only rational representation invariants. -/
theorem powerOk {x : Gaussian} (hx : Canonical x) (p q : I64) {candidate : Option Rational}
    (hc : ∀ r ∈ candidate, Normal r) (run : Exec) {z}
    (h : Gaussian.power_with_root x p q candidate run = ok (.Ok z)) :
    powerResult (denote x) ((p.val : ℂ) / (q.val : ℂ)) (.Ok z) := by
  have pzero : p = 0#i64 ↔ p.val = 0 := by scalar_tac
  have qone : q = 1#i64 ↔ q.val = 1 := by scalar_tac
  simp only [Gaussian.power_with_root,pzero,qone,zeroEq x hx,real_test x hx.2,
    bind_ok,decide_eq_true_eq,zero_mk] at h
  split at h
  · simp at h; subst z; trivial
  have qp : 0 < q.val := by scalar_tac
  split at h
  · rename_i q1
    simpa [q1] using integerOk hx p run h
  have qgt : 1 < q.val := by omega
  split at h
  · rename_i p0
    simpa [p0] using integerOk hx p run h
  rename_i pne
  split at h
  · rename_i xzero
    rw [xzero]
    split at h <;> simp at h <;> subst z
    · exact zero_power _ (by rw [ratio_re]; exact div_pos (by exact_mod_cast (show 0 < p.val by scalar_tac)) (by exact_mod_cast qp))
    · simp only [powerResult,Cedar.Rules.PowerDefined,ne_eq,not_true_eq_false,false_or]
      exact not_or.mpr ⟨ratio_ne p q pne qp,by
        rw [ratio_re,div_pos_iff_of_pos_right (by exact_mod_cast qp)]
        exact_mod_cast (show ¬ 0 < p.val by scalar_tac)⟩
  rename_i xnz
  split at h
  · rename_i xreal
    split at h
    · simp at h; subst z; trivial
    · exact realOk hx p q hc run xreal xnz qgt h
  · simp at h; subst z; trivial
