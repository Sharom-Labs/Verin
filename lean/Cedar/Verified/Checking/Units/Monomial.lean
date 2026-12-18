module
public import Cedar.Verified.Checking.Units.Semantics
public import Cedar.Verified.Checking.Storage
public import Cedar.Verified.Checking.Power
import all Cedar.Verified.Checking.Gaussian

/-! Representation of a rational coefficient and a dense vector of principal
    exponents. At a possibly zero axis, every stored exponent is nonnegative. -/
@[expose] public noncomputable section
open Aeneas Std Result WP cedar_arithmetic integer rational
open cedar_checking.core.units cedar_checking.core.gaussian
open scoped BigOperators
namespace Cedar.Verified.Checking.Units
open Poly (Exec)
open Returned

def expAt (xs : List Rational) (i : ℕ) : ℚ := (xs[i]?.map ratValue).getD 0

def WellFormed (axis : ℕ → ℂ) (m : Monomial) : Prop :=
  Normal m.coefficient ∧ (∀ x ∈ m.exponents.val, Normal x) ∧
    ∀ i, i < m.exponents.val.length → (axis i ≠ 0 ∨ 0 ≤ expAt m.exponents.val i)

def eval (axis : ℕ → ℂ) (m : Monomial) : ℂ :=
  (ratValue m.coefficient : ℂ) * ∏ i ∈ Finset.range m.exponents.val.length, pow (axis i) (expAt m.exponents.val i)

theorem wholeOk {q : Rational} (hq : Normal q) {e : I64} (h : whole q = ok (some e)) :
    ratValue q = (e.val : ℚ) := by
  simp only [whole, is_integer_eq _ hq, bind_ok, decide_eq_true_eq, Rational.impl.numerator] at h
  split at h
  · rename_i d
    have narrow (z : Integer) : Integer.to_i64 z ⦃ r => ∀ i, r = some i → i.val = value z ⦄ := by
      rcases z with ⟨i|b⟩ <;> simp [Integer.to_i64, value]
    rw [ratValue,d,Int.cast_one,div_one, (post (narrow _) h e rfl)]
  · simp at h

theorem integral {q : Rational} (_hq : Normal q) (h : value q.denominator = 1) :
    ∃ z : ℤ, ratValue q = z := ⟨value q.numerator, by simp [ratValue,h]⟩

theorem negativeOfRat {q : Rational} (hq : Normal q) {s : I32} (h : Rational.signum q = ok s) :
    s < 0#i32 ↔ ratValue q < 0 := by
  have es := post (signum_spec _ hq.num) h
  change s.val = (value q.numerator).sign at es
  rw [show s < 0#i32 ↔ s.val < 0 by scalar_tac, es, ratValue,
    div_lt_iff₀ (show (0:ℚ) < value q.denominator by exact_mod_cast hq.pos), zero_mul]
  have e : ((value q.numerator : ℤ) : ℚ) < 0 ↔ value q.numerator < 0 := by exact_mod_cast Iff.rfl
  rw [e]
  rcases _root_.lt_trichotomy (value q.numerator) 0 with h | h | h
  · simp [Int.sign_eq_neg_one_of_neg h,h]
  · simp [h]
  · simp [Int.sign_eq_one_of_pos h,not_lt_of_gt h]

private theorem set_eval (axis : ℕ → ℂ) (m : Monomial) (i : Usize) (q : Rational)
    (hi : i.val < m.exponents.val.length) (hm : WellFormed axis m)
    (hq : Normal q) (p : ℚ) (eq : ratValue q = expAt m.exponents.val i.val + p)
    (domain : axis i.val ≠ 0 ∨ 0 ≤ p) :
    WellFormed axis {m with exponents := m.exponents.set i q} ∧
    eval axis {m with exponents := m.exponents.set i q} = eval axis m * pow (axis i.val) p := by
  have listEq : (m.exponents.set i q).val = m.exponents.val.set i.val q := by
    simp [alloc.vec.Vec.set, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val]
  have len : (m.exponents.set i q).val.length = m.exponents.val.length := by rw [listEq,List.length_set]
  have atEq : ∀ j, j < m.exponents.val.length → expAt (m.exponents.set i q).val j =
      if j = i.val then ratValue q else expAt m.exponents.val j := by
    intro j hj
    by_cases eq : j = i.val
    · subst j; simp [expAt,listEq,hi]
    · simp [expAt,listEq,hj,eq]
  constructor
  · refine ⟨hm.1,?_,?_⟩
    · intro y hy
      rw [listEq] at hy
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
      by_cases e : j = i.val
      · subst j; simpa using hq
      · rw [List.getElem_set_of_ne (Ne.symm e)]
        exact hm.2.1 _ (List.getElem_mem _)
    · intro j hj
      change j < (m.exponents.set i q).val.length at hj
      rw [len] at hj
      change axis j ≠ 0 ∨ 0 ≤ expAt (m.exponents.set i q).val j
      rw [atEq j hj]
      split
      · rename_i e; subst j
        rcases domain with h | h
        · exact .inl h
        · exact (hm.2.2 _ hi).imp_right (fun e => eq ▸ add_nonneg e h)
      · exact hm.2.2 _ hj
  · simp only [eval,len]
    let s := Finset.range m.exponents.val.length
    have mem : i.val ∈ s := Finset.mem_range.mpr hi
    have same : (∏ j ∈ s.erase i.val, pow (axis j) (expAt (m.exponents.set i q).val j)) =
        ∏ j ∈ s.erase i.val, pow (axis j) (expAt m.exponents.val j) := by
      apply Finset.prod_congr rfl
      intro j hj
      obtain ⟨ne, lt⟩ := Finset.mem_erase.mp hj
      rw [atEq j (Finset.mem_range.mp lt), ite_eq_right ne]
    change (ratValue m.coefficient : ℂ) * (∏ j ∈ s, pow (axis j) (expAt (m.exponents.set i q).val j)) = _
    rw [← Finset.prod_erase_mul s _ mem, ← Finset.prod_erase_mul s (fun j => pow (axis j) (expAt m.exponents.val j)) mem,
      same, atEq _ hi, ite_eq_left rfl, eq, pow_add _ _ _ (by
        rcases domain with h | h
        · exact .inl h
        · exact (hm.2.2 _ hi).imp_right (fun e => ⟨e,h⟩))]
    simp only [mul_assoc]

theorem axisOk {axis : ℕ → ℂ} {m out : Monomial} {i : Usize} {p : Rational} {run : Exec}
    (hm : WellFormed axis m) (hi : i.val < m.exponents.val.length) (hp : Normal p)
    (domain : axis i.val ≠ 0 ∨ 0 ≤ ratValue p)
    (h : raise_axis m i p run = ok (.Ok (), out)) :
    WellFormed axis out ∧ out.exponents.val.length = m.exponents.val.length ∧
      eval axis out = eval axis m * pow (axis i.val) (ratValue p) := by
  simp only [raise_axis, Dense.vecRead _ _ hi, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨r,hr,h⟩ := splitBind h
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,error.ArithmeticError.Insts.CoreConvertFromInterrupt.from] at h
  rename_i q
  obtain ⟨t,ht,h⟩ := splitBind h
  have ht' := post (alloc.vec.Vec.index_mut_usize_spec m.exponents i hi) ht
  obtain ⟨hq,eq⟩ := qSumHolds run _ _ q (hm.2.1 _ (List.getElem_mem _)) hp hr
  rcases t with ⟨_,_⟩
  simp at h
  obtain ⟨_,ek⟩ := ht'
  subst out
  rw [ek]
  have e : ratValue q = expAt m.exponents.val i.val + ratValue p := by simpa [expAt,hi] using eq
  obtain ⟨a,b⟩ := set_eval axis m i q hi hm hq _ e domain
  exact ⟨a,by simp,b⟩

private theorem set_coefficient {axis : ℕ → ℂ} {m : Monomial} {b q : Rational} {run : Exec}
    (hm : WellFormed axis m) (hb : Normal b)
    (h : Rational.multiply m.coefficient b run = ok (.Ok q)) :
    WellFormed axis {m with coefficient := q} ∧
      eval axis {m with coefficient := q} = eval axis m * (ratValue b : ℂ) := by
  obtain ⟨hq,eq⟩ := qProductHolds run _ _ q hm.1 hb h
  exact ⟨⟨hq,hm.2⟩,by simp only [eval,eq,Rat.cast_mul]; ring⟩

theorem scaleOk {axis : ℕ → ℂ} {m out : Monomial} {b p : Rational} {run : Exec}
    (hm : WellFormed axis m) (hb : Normal b) (hp : Normal p)
    (h : scale b p m run = ok (.Ok true, out)) :
    WellFormed axis out ∧ out.exponents.val.length = m.exponents.val.length ∧
      eval axis out = eval axis m * pow (ratValue b : ℂ) (ratValue p) := by
  simp only [scale, ratClone, rat_zero, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨e,he,h⟩ := splitBind h
  cases e with
  | none => simp at h
  | some e =>
    have ex := wholeOk hp he
    simp only [] at h
    split at h
    · rename_i eq
      subst e
      obtain ⟨r,hr,h⟩ := splitBind h
      cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,error.ArithmeticError.Insts.CoreConvertFromInterrupt.from] at h
      subst out
      obtain ⟨a,b⟩ := set_coefficient hm hb hr
      exact ⟨a,rfl,by simpa [ex] using b⟩
    · obtain ⟨r,hr,h⟩ := splitBind h
      cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,error.ArithmeticError.Insts.CoreConvertFromInterrupt.from] at h
      rename_i x
      cases x <;> simp at h
      rename_i z
      obtain ⟨nz,_,_,pz⟩ := integerOk (x := ⟨b,⟨⟨.Small 0#i64⟩,⟨.Small 1#i64⟩⟩⟩)
        ⟨hb,zero_normal.1⟩ e run hr
      have eb : denote (⟨b,⟨⟨.Small 0#i64⟩,⟨.Small 1#i64⟩⟩⟩ : Gaussian) = (ratValue b : ℂ) :=
        real_cast _ zero_normal.2
      have eq : (ratValue z.real : ℂ) = pow (ratValue b : ℂ) (ratValue p) := by
        rw [pow,ex,Rat.cast_intCast]
        -- An integral power of a real number is real.
        have realPower : denote z = ((ratValue b ^ e.val : ℚ) : ℂ) := by
          rw [pz,eb,Complex.cpow_intCast,Rat.cast_zpow]
        have e' : ratValue z.real = ratValue b ^ e.val := by
          have := congrArg Complex.re realPower
          simp [denote] at this
          exact_mod_cast this
        rw [e',← realPower,pz,eb]
      obtain ⟨r,hr,h⟩ := splitBind h
      cases r with
      | Err _ => simp at h
      | Ok _ =>
        simp at h
        subst out
        obtain ⟨a,b⟩ := set_coefficient hm nz hr
        exact ⟨a,rfl,eq ▸ b⟩

end Cedar.Verified.Checking.Units
