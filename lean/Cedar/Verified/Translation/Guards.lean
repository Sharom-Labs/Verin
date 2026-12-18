module

public import Cedar.Verified.Translation.Domains

/-! A refusal is a normal return, not a false proposition. For accepted
    guards we prove that both interpretations produce `some` of the same
    proposition, so equality cannot hold by simultaneous type failure. -/
public section
namespace Cedar.Verified.Translation
open Aeneas.Std cedar_lean.translation.core

@[expose] def Checked {α β : Type} (run : Result (Option α)) (valid : Prop)
    (src : Option β) (eval : α → Option β) : Prop :=
  ∃ out, run = .ok out ∧ ∀ t, out = some t → valid → ∃ p, src = some p ∧ eval t = some p

private theorem refused {α β : Type} {run : Result (Option α)} {valid : Prop}
    {src : Option β} {eval : α → Option β} (h : run = .ok none) : Checked run valid src eval :=
  ⟨none, h, by simp⟩

private theorem accepted {α β : Type} {run : Result (Option α)} {valid : Prop}
    {src : Option β} {eval : α → Option β} (t : α) (h : run = .ok (some t))
    (e : valid → ∃ p, src = some p ∧ eval t = some p) : Checked run valid src eval := by
  refine ⟨some t, h, ?_⟩
  intro u htu
  rw [← Option.some.inj htu]
  exact e

/-- `total` tests for absence of obligations, not whether they happen
    to hold in the current environment. Only the forward implication is needed. -/
private theorem totalResult (env : Env) (a : Expr) :
    ∃ b, total a = .ok b ∧ (b = true → validExpr env a → sourceDefined env a) := by
  obtain ⟨cs, h, e⟩ := domainResult env a
  cases cs with
  | Empty =>
    refine ⟨true, by simp [total, h], fun _ hv => ?_⟩
    simpa [Represents, astProps, AllTrue] using e hv
  | One | Pair => exact ⟨false, by simp [total, h], by simp⟩

private theorem comparison (env : Env) (rel : Relation) (a b : Expr) :
    Checked (condition (.Compare rel a b)) (validGuard env (.Compare rel a b))
      (sourceProp env (.Compare rel a b)) (astProp env) := by
  obtain ⟨ta, ha, da⟩ := totalResult env a
  obtain ⟨tb, hb, db⟩ := totalResult env b
  cases ta with
  | false => exact refused (by cases rel <;> rw [condition] <;> simp [ha])
  | true =>
    cases tb with
    | false => exact refused (by cases rel <;> rw [condition] <;> simp [ha, hb])
    | true =>
      obtain ⟨sa, ca, ra, ia, ac, ar, _, ea⟩ := selectValue env a
      obtain ⟨sb, cb, rb, ib, bc, br, _, eb⟩ := selectValue env b
      have complexCase (h : condition (.Compare rel a b) = .ok (some (.Compare rel ca cb))) :
          Checked (condition (.Compare rel a b)) (validGuard env (.Compare rel a b))
            (sourceProp env (.Compare rel a b)) (astProp env) := by
        apply accepted _ h
        intro hv
        rw [validGuard] at hv
        have x := da rfl hv.1
        have y := db rfl hv.2
        simp [sourceProp, astProp, x, y, valueSelection env a ca hv.1 x ac,
          valueSelection env b cb hv.2 y bc]
        exact ⟨_, Iff.rfl⟩
      have realCase (u : sa = true) (v : sb = true)
          (h : condition (.Compare rel a b) = .ok (some (.Compare rel ra rb))) :
          Checked (condition (.Compare rel a b)) (validGuard env (.Compare rel a b))
            (sourceProp env (.Compare rel a b)) (astProp env) := by
        apply accepted _ h
        intro hv
        rw [validGuard] at hv
        have x := da rfl hv.1
        have y := db rfl hv.2
        obtain ⟨_, hx, ex⟩ := ea hv.1 u
        obtain ⟨_, hy, ey⟩ := eb hv.2 v
        simp [sourceProp, astProp, x, y, hx, hy, ex x, ey y]
        exact ⟨_, Iff.rfl⟩
      cases rel <;> cases sa <;> cases sb <;> solve
        | apply realCase rfl rfl; rw [condition]; simp [ha, hb, ia, ib, ar, br]
        | apply complexCase; rw [condition]; simp [ha, hb, ia, ib, ac, bc]

mutual
  theorem guardResult (env : Env) (p : Condition) :
      Checked (condition p) (validGuard env p) (sourceProp env p) (astProp env) := by
    cases p with
    | Truth b =>
      exact accepted (.Truth b) (by simp [condition]) (by intro _; exact ⟨b = true, by simp [sourceProp], by simp [astProp]⟩)
    | Compare rel a b => exact comparison env rel a b
    | Member a dom =>
      obtain ⟨t, ht, dt⟩ := totalResult env a
      cases t with
      | false => exact refused (by rw [condition]; simp [ht])
      | true =>
        obtain ⟨_, c, _, _, hc, _⟩ := selectValue env a
        apply accepted (.Member c dom) (by rw [condition]; simp [ht, hc])
        intro hv
        rw [validGuard] at hv
        have hd := dt rfl hv
        simp [sourceProp, astProp, hd, valueSelection env a c hv hd hc]
        exact ⟨_, Iff.rfl⟩
    | Not p =>
      obtain ⟨out, h, e⟩ := guardResult env p
      cases out with
      | none => exact refused (by rw [condition]; simp [h])
      | some t =>
        apply accepted (.Not t) (by rw [condition]; simp [h])
        intro hv
        rw [validGuard] at hv
        obtain ⟨_, hs, ht⟩ := e t rfl hv
        simp [sourceProp, astProp, hs, ht]
        exact ⟨_, Iff.rfl⟩
    | Connect op ps =>
      obtain ⟨out, h, e⟩ := guardsResult env ps
      cases out with
      | none => exact refused (by rw [condition]; simp [h])
      | some ts =>
        apply accepted (.Connect op ts) (by rw [condition]; simp [h])
        intro hv
        rw [validGuard] at hv
        obtain ⟨_, hs, ht⟩ := e ts rfl hv
        simp [sourceProp, astProp, hs, ht]
        exact ⟨_, Iff.rfl⟩

  theorem guardsResult (env : Env) (ps : Items Condition) :
      Checked (conditions ps) (validGuards env ps) (sourceProps env ps) (astProps env) := by
    cases ps with
    | Empty => exact accepted .Empty (by simp [conditions]) (by simp [sourceProps, astProps])
    | One p =>
      obtain ⟨out, h, e⟩ := guardResult env p
      cases out with
      | none => exact refused (by rw [conditions]; simp [h])
      | some t =>
        apply accepted (.One t) (by rw [conditions]; simp [h])
        intro hv
        rw [validGuards] at hv
        obtain ⟨_, hs, ht⟩ := e t rfl hv
        simp [sourceProps, astProps, hs, ht]
    | Pair l r =>
      obtain ⟨left, hl, el⟩ := guardsResult env l
      obtain ⟨right, hr, er⟩ := guardsResult env r
      cases left with
      | none => exact refused (by rw [conditions]; simp [hl])
      | some x =>
        cases right with
        | none => exact refused (by rw [conditions]; simp [hl, hr])
        | some y =>
          apply accepted (.Pair x y) (by rw [conditions]; simp [hl, hr])
          intro hv
          rw [validGuards] at hv
          obtain ⟨_, hs, ht⟩ := el x rfl hv.1
          obtain ⟨_, hu, hw⟩ := er y rfl hv.2
          simp [sourceProps, astProps, hs, ht, hu, hw]
end

theorem guardMeaning :
    ∀ env source target, validGuard env source → condition source = .ok (some target) →
      astProp env target = sourceProp env source := by
  intro env source target hv h
  obtain ⟨_, ho, e⟩ := guardResult env source
  obtain ⟨_, hs, ht⟩ := e target (Result.ok_injective (ho.symm.trans h)) hv
  exact ht.trans hs.symm

end Cedar.Verified.Translation
