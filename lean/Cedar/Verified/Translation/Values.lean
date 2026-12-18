module

public import Cedar.Verified.Translation.Semantics

/-! The emitted operand of a pole test must typecheck even *outside* its
    domain. Its value need agree with Cedar only inside the domain. Prove
    both facts at once, for complex emission and for the real fast path. -/
public section
namespace Cedar.Verified.Translation

open Aeneas.Std cedar_lean.translation.core
open scoped ComplexOrder

/-- Both emitters terminate on every input. Real emission is used only
    following a successful real selection test. -/
@[expose] def Selection {α : Type} (test : Result Bool) (emit : «Sort» → Result α)
    (eval : «Sort» → α → Option Scalar) (valid defined : Prop) (z : ℂ) : Prop :=
  ∃ b c r, test = .ok b ∧ emit .Complex = .ok c ∧ emit .Real = .ok r ∧
    (valid → ∃ x : ℂ, eval .Complex c = some (.complex x) ∧ (defined → x = z)) ∧
    (valid → b = true → ∃ y : ℝ, eval .Real r = some (.real y) ∧ (defined → (y : ℂ) = z))

@[expose] def Selected (env : Env) (a : Expr) : Prop :=
  Selection (real a) (value a) (fun _ => astValue env) (validExpr env a) (sourceDefined env a) (sourceValue env a)

private theorem castFunction (f : Function) (x : ℝ) (h : f = .Log → 0 ≤ x) :
    (realFunction f x : ℂ) = complexFunction f x := by
  cases f <;> simp [realFunction, complexFunction, Complex.ofReal_tan, Complex.ofReal_sinh,
    Complex.ofReal_cosh, Complex.norm_real]
  exact Complex.ofReal_log (h rfl)

private theorem selectCall (env : Env) (f : Function) (a : Expr) (nn : Bool)
    (ha : Selected env a) : Selected env (.mk (.Apply f a) nn) := by
  obtain ⟨b, c, r, hb, hc, hr, ec, er⟩ := ha
  obtain ⟨useReal, ht, huse⟩ : ∃ u, real_application f a = .ok u ∧
      (u = true → b = true ∧ (f = .Log → a.nonnegative = true)) := by
    cases f <;> cases hn : a.nonnegative <;> simp [real_application, hn, hb]
  have fast (hv : validExpr env (.mk (.Apply f a) nn)) (hu : useReal = true) :
      ∃ y : ℝ, astValue env (.Apply f .Real r) = some (.real y) ∧
        (sourceDefined env (.mk (.Apply f a) nn) → (y : ℂ) = sourceValue env (.mk (.Apply f a) nn)) := by
    have va : validExpr env a := by rw [validExpr] at hv; exact hv.2
    obtain ⟨x, hx, he⟩ := er va (huse hu).1
    refine ⟨realFunction f x, by simp [astValue, hx], fun hd => ?_⟩
    rw [sourceDefined.eq_def] at hd
    rw [sourceValue, ← he hd.1]
    apply castFunction
    intro hf
    have hn := (huse hu).2 hf
    have hs : 0 ≤ sourceValue env a := by
      cases a with
      | mk kind sign => rw [validExpr.eq_def] at va; exact va.1 hn hd.1
    rw [← he hd.1] at hs
    simpa using hs
  cases hu : useReal with
  | true =>
    refine ⟨true, .Cast (.Apply f .Real r), .Apply f .Real r, ?_, ?_, ?_, ?_, fun hv _ => fast hv hu⟩
    · simp [real, ht, hu]
    · rw [value]; simp only [Expr.kind]; rw [application]; simp [ht, hu, hr]
    · rw [value]; simp only [Expr.kind]; rw [application]; simp [hr]
    · intro hv
      obtain ⟨x, hx, he⟩ := fast hv hu
      exact ⟨x, by change astValue env (.Cast _) = _; rw [astValue, hx]; rfl, he⟩
  | false =>
    refine ⟨false, .Apply f .Complex c, .Apply f .Real r, ?_, ?_, ?_, ?_, by simp⟩
    · simp [real, ht, hu]
    · rw [value]; simp only [Expr.kind]; rw [application]; simp [ht, hu, hc]
    · rw [value]; simp only [Expr.kind]; rw [application]; simp [hr]
    · intro hv
      rw [validExpr] at hv
      obtain ⟨x, hx, he⟩ := ec hv.2
      refine ⟨complexFunction f x, by simp [astValue, hx], fun hd => ?_⟩
      rw [sourceDefined.eq_def] at hd
      rw [sourceValue, he hd.1]

mutual
  theorem selectValue (env : Env) (a : Expr) : Selected env a := by
    rcases a with ⟨kind, nn⟩
    cases kind with
    | Literal i neg =>
      exact ⟨true, .Literal i .Complex, .Literal i .Real, by simp [real], by simp [value],
        by simp [value], by simp [astValue, sourceValue], by simp [astValue, sourceValue]⟩
    | Variable i sort =>
      cases sort with
      | Real =>
        refine ⟨true, .Cast (.Variable i), .Variable i, by simp [real], by simp [value],
          by simp [value], ?_, ?_⟩
        all_goals cases h : env.symbol i <;> simp [validExpr, astValue, sourceValue, h, Scalar.toComplex]
      | Complex =>
        refine ⟨false, .Variable i, .Variable i, by simp [real], by simp [value],
          by simp [value], ?_, by simp⟩
        cases h : env.symbol i <;> simp [validExpr, astValue, sourceValue, h, Scalar.toComplex]
    | Apply f a => exact selectCall env f a nn (selectValue env a)
    | Arithmetic op args =>
      obtain ⟨b, c, r, hb, hc, hr, ec, er⟩ := selectValues env op args
      refine ⟨b, .Arithmetic op .Complex c, .Arithmetic op .Real r, by simp [real, hb],
        by simp [value, hc], by simp [value, hr], ?_, ?_⟩
      · intro hv; rw [validExpr] at hv
        simpa [astValue, sourceDefined, sourceValue] using ec hv.2
      · intro hv; rw [validExpr] at hv
        simpa [astValue, sourceDefined, sourceValue] using er hv.2
    | Power a b =>
      obtain ⟨_, c, _, _, hc, _, ec, _⟩ := selectValue env a
      obtain ⟨_, d, _, _, hd, _, ed, _⟩ := selectValue env b
      refine ⟨false, .Power c d, .Power c d, by simp [real], by simp [value, hc, hd],
        by simp [value, hc, hd], ?_, by simp⟩
      intro hv
      simp only [validExpr] at hv
      obtain ⟨x, hx, ex⟩ := ec hv.2.1
      obtain ⟨y, hy, ey⟩ := ed hv.2.2
      refine ⟨x ^ y, by simp [astValue, hx, hy], fun h => ?_⟩
      rw [sourceDefined] at h
      rw [sourceValue, ex h.1, ey h.2.1]

  theorem selectValues (env : Env) (op : Arithmetic) (args : Items Expr) :
      Selection (all_real args) (values args) (astValues env op)
        (validArgs env args) (argsDefined env args) (sourceValues env op args) := by
    cases args with
    | Empty =>
      refine ⟨true, .Empty, .Empty, by simp [all_real], by simp [values], by simp [values], ?_, ?_⟩
      all_goals cases op <;> simp [astValues, sourceValues, unit]
    | One a =>
      obtain ⟨b, c, r, hb, hc, hr, ec, er⟩ := selectValue env a
      refine ⟨b, .One c, .One r, by simp [all_real, hb], by simp [values, hc], by simp [values, hr], ?_, ?_⟩
      · simpa [astValues, validArgs, argsDefined, sourceValues] using ec
      · simpa [astValues, validArgs, argsDefined, sourceValues] using er
    | Pair l r =>
      obtain ⟨b, c, u, hb, hc, hu, ec, eu⟩ := selectValues env op l
      obtain ⟨d, e, v, hd, he, hv, ee, ev⟩ := selectValues env op r
      refine ⟨b && d, .Pair c e, .Pair u v, by cases b <;> simp [all_real, hb, hd],
        by simp [values, hc, he], by simp [values, hu, hv], ?_, ?_⟩
      · intro h
        rw [validArgs] at h
        obtain ⟨x, hx, ex⟩ := ec h.1
        obtain ⟨y, hy, ey⟩ := ee h.2
        refine ⟨combine op x y, by simp [astValues, hx, hy], fun hs => ?_⟩
        rw [argsDefined] at hs
        rw [sourceValues, ex hs.1, ey hs.2]
      · intro h ht
        rw [validArgs] at h
        rw [Bool.and_eq_true] at ht
        obtain ⟨x, hx, ex⟩ := eu h.1 ht.1
        obtain ⟨y, hy, ey⟩ := ev h.2 ht.2
        refine ⟨match op with | .Sum => x + y | .Product => x * y, by cases op <;> simp [astValues, hx, hy], fun hs => ?_⟩
        rw [argsDefined] at hs
        rw [sourceValues, ← ex hs.1, ← ey hs.2]
        cases op <;> simp [combine]
end

/-- On the source domain, complex emission selects the principal value,
    including when the translator uses a real call followed by a cast. -/
theorem valueSelection :
    ∀ env expr ast, validExpr env expr → sourceDefined env expr →
      value expr .Complex = .ok ast → astValue env ast = some (.complex (sourceValue env expr)) := by
  intro env expr ast hv hd h
  obtain ⟨_, c, _, _, hc, _, ec, _⟩ := selectValue env expr
  obtain ⟨x, hx, he⟩ := ec hv
  rw [← Result.ok_injective (hc.symm.trans h), ← he hd]
  exact hx

end Cedar.Verified.Translation
